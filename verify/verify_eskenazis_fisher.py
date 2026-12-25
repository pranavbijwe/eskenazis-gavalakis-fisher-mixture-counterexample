#!/usr/bin/env python3
"""
Dual-engine certified verification of the counterexample to
Eskenazis & Gavalakis, Section 1.1 Question `q:fi`
(Mathematika 70(2) (2024), e12246; arXiv:2308.15997v3).

Counterexample:
  X = sqrt(V) Z, Z ~ N(0,1), V in {1, 1000} equiprobable. For n = 2 i.i.d.
  copies X1, X2 and S_t = sqrt(t) X1 + sqrt(1-t) X2, the mixture is
      4 equal-weight Gaussians with variances 1, t+(1-t)M, (1-t)+tM, M.
  At t = 1/50 (unit vector a = (1/sqrt(50), 7/sqrt(50))):
      I(S_{1/50}) < I(S_{1/2}) < I(S_0) = I(X1).
  At t = 1/2, g''(1/2) changes sign at M_* ~ 67.3416202:
      M = 2    : g''(1/2) > 0   (diagonal is a local/global winner here)
      M = 100  : g''(1/2) < 0   (diagonal is a strict local maximum)
      M = 1000 : g''(1/2) < 0, and I(S_{1/50}) < I(S_{1/2}) < I(S_0).

Two independent 256-bit certified engines:
  Engine 1: pure mpmath.iv elementary 1st-order midpoint interval quadrature
            (|int_a^b q - h q(m)| <= h^2/4 sup|q'|) + 1-line Cauchy-Schwarz
            analytic tail bound. Zero flint/Arb dependence.
  Engine 2: flint.arb (acb.integral, 256 bits) + Cauchy-Schwarz tail bound;
            direct symmetry-reduced formula for g''(1/2) with sharp
            e^{-alpha x^2} tail, alpha = (1/U - 1/M)/2.

All comparisons are certified interval comparisons; no floating-point
decision is trusted. Also runs 7 Red-Beam controls (3 positive controls,
1 symmetry control, 3 planted-error / hypothesis-drop rejections).
"""
import sys
import time
from decimal import Decimal
from fractions import Fraction as F

import mpmath
from mpmath import iv
import flint
from flint import arb, acb, fmpq

iv.prec = 256
flint.ctx.prec = 256
mpmath.mp.dps = 120


# ==============================================================================
# Exact mixture constructor with strict validation
# ==============================================================================
def build_mixture(variances, weights):
    """Exact Fraction representation {v: w}; requires v > 0, w >= 0, sum(w) == 1."""
    if len(variances) != len(weights) or len(variances) == 0:
        raise ValueError("variances and weights must be non-empty of equal length")
    mix = {}
    for v, w in zip(variances, weights):
        v, w = F(v), F(w)
        if v <= 0:
            raise ValueError(f"non-positive variance {v}")
        if w < 0:
            raise ValueError(f"negative weight {w}")
        if w > 0:
            mix[v] = mix.get(v, F(0)) + w
    if sum(mix.values()) != 1:
        raise ValueError(f"weights sum to {sum(mix.values())} != 1")
    return mix


def two_point_sum_mixture(t, M, p=F(1, 2), v1=F(1)):
    """Distribution of S_t = sqrt(t) X_1 + sqrt(1-t) X_2 for V in {v1, M}."""
    t, M, p, v1 = F(t), F(M), F(p), F(v1)
    assert F(0) <= t <= F(1), "t must be in [0, 1]"
    q = F(1) - p
    vs = [v1, M, t * v1 + (1 - t) * M, t * M + (1 - t) * v1]
    ws = [p * p, q * q, p * q, p * q]
    return build_mixture(vs, ws)


# ==============================================================================
# ENGINE 1: pure mpmath.iv midpoint interval quadrature + Cauchy-Schwarz tail
# ==============================================================================
def iv_frac(q):
    q = F(q)
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def iv_eval_q_and_qp(mix_iv, x):
    """q(x) = (f'(x))^2/f(x) and q'(x) in mpmath.iv."""
    f = iv.mpf(0)
    fp = iv.mpf(0)
    fpp = iv.mpf(0)
    x2 = x * x
    for v, pref in mix_iv:
        c = pref * iv.exp(-x2 / (2 * v))
        f += c
        fp += -(x / v) * c
        fpp += ((x2 - v) / (v * v)) * c
    q = (fp * fp) / f
    qp = (fp / f) * (2 * fpp - q)
    return q, qp


def iv_fisher_enclosure(mix, mesh, R):
    """
    Certified enclosure [lo, hi] of I(f) = 2 int_0^inf q(x) dx using only
    mpmath.iv:
      - midpoint rule on each [a,b] with error <= (b-a)^2/4 sup_{[a,b]} |q'|;
      - Cauchy-Schwarz tail on [R,inf):
          2 int_R^inf q <= sum_j (w_j/v_j) sqrt(2/pi) (z_j + 1/z_j) e^{-z_j^2/2},
          z_j = R/sqrt(v_j).
    Returns (lo, hi) as real mpmath endpoints with lo <= I(f) <= hi.
    """
    sqrt2pi = iv.sqrt(2 * iv.pi)
    sqrt2_over_pi = iv.sqrt(2 / iv.pi)
    mix_iv = []
    for v, w in sorted(mix.items()):
        vv = iv_frac(v)
        ww = iv_frac(w)
        mix_iv.append((vv, ww / (sqrt2pi * iv.sqrt(vv))))

    acc = iv.mpf(0)
    for a_f, b_f in zip(mesh[:-1], mesh[1:]):
        a = iv_frac(a_f)
        b = iv_frac(b_f)
        h = b - a
        m = (a + b) / 2
        box = iv.mpf([a.a, b.b])
        qm, _ = iv_eval_q_and_qp(mix_iv, m)
        _, qp_box = iv_eval_q_and_qp(mix_iv, box)
        max_qp = max(abs(qp_box.a), abs(qp_box.b))
        err_hi = (h * h / 4) * iv.mpf(max_qp)
        acc += h * qm + iv.mpf([-err_hi.b, err_hi.b])

    finite_iv = 2 * acc

    R_iv = iv_frac(R)
    tail_upper = iv.mpf(0)
    for v, w in sorted(mix.items()):
        vv = iv_frac(v)
        ww = iv_frac(w)
        z = R_iv / iv.sqrt(vv)
        tail_upper += (ww / vv) * sqrt2_over_pi * (z + 1 / z) * iv.exp(-(z * z) / 2)

    return finite_iv.a, (finite_iv + iv.mpf([0, tail_upper.b])).b


def make_graded_mesh(R, fine_end=10, fine_step=F(1, 40)):
    """Exact Fraction mesh on [0, R], uniform near 0 and doubling in the tail."""
    pts = []
    x = F(0)
    while x < min(F(fine_end), F(R)):
        pts.append(x)
        x += fine_step
    x = min(F(fine_end), F(R))
    step = fine_step * 2
    while x < F(R):
        pts.append(x)
        nxt = min(x + step, F(R))
        if nxt >= 2 * step * 20:
            step *= 2
        x = nxt
    pts.append(F(R))
    return pts


# ==============================================================================
# ENGINE 2: flint.arb (acb.integral) + Cauchy-Schwarz tail + sharp g'' tail
# ==============================================================================
def A(q):
    q = F(q)
    return arb(fmpq(q.numerator, q.denominator))


def C(q):
    q = F(q)
    return acb(fmpq(q.numerator, q.denominator))


ARB_SQRT2PI = (A(2) * arb.pi()).sqrt()
ARB_SQRT2_OVER_PI = (A(2) / arb.pi()).sqrt()


def arb_fisher_enclosure(mix, splits, R):
    """Independent Arb enclosure of I(f) using Cauchy-Schwarz tail bound."""
    comps = [(A(v), A(w) / (ARB_SQRT2PI * A(v).sqrt())) for v, w in sorted(mix.items())]

    def integrand(x, analytic):
        f = acb(0)
        fp = acb(0)
        x2 = x * x
        for va, pref in comps:
            c = pref * (-x2 / (2 * va)).exp()
            f += c
            fp += -(x / va) * c
        return (fp * fp) / f

    total = acb(0)
    for a, b in zip(splits[:-1], splits[1:]):
        total += acb.integral(integrand, C(a), C(b),
                              rel_tol=arb(2) ** (-200), abs_tol=arb(2) ** (-200))
    I_fin = 2 * total.real

    Ra = A(R)
    tail = arb(0)
    for v, w in sorted(mix.items()):
        va, wv = A(v), A(w)
        z = Ra / va.sqrt()
        tail += (wv / va) * ARB_SQRT2_OVER_PI * (z + 1 / z) * (-z * z / 2).exp()

    lo = I_fin.mid() - I_fin.rad()
    hi = I_fin.mid() + I_fin.rad() + (tail.mid() + tail.rad())
    return lo, hi


def arb_gpp_half_enclosure(M, p=F(1, 2), v1=F(1), splits=None, R=None):
    """
    Certified enclosure of g''(1/2) using the exact symmetry at t = 1/2
    (where f_t(x,1/2) = 0 and g_t(x,1/2) = 0 identically):
        d_t^2 q(x, 1/2) = x^2 (2 g g_tt f - g^2 f_tt) / f^2.
    Sharp tail on [R, inf) decays like e^{-alpha x^2},
    alpha = (1/U - 1/M)/2, U = (v1 + M)/2.
    """
    M, p, v1 = F(M), F(p), F(v1)
    assert v1 > 0 and M >= v1
    q = F(1) - p
    U = (v1 + M) / 2
    s = M - v1
    if s == 0:
        return arb(0), arb(0)

    V1c, V2c, Uc = C(v1), C(M), C(U)
    P2c, Q2c, PQc = C(p * p), C(q * q), C(2 * p * q)
    factor_tt = C(2 * p * q * s * s)
    pref1 = P2c / (ARB_SQRT2PI * V1c.sqrt())
    pref2 = Q2c / (ARB_SQRT2PI * V2c.sqrt())
    prefU = PQc / (ARB_SQRT2PI * Uc.sqrt())
    prefU_unit = C(1) / (ARB_SQRT2PI * Uc.sqrt())

    def d2q_integrand(x, analytic):
        y = x * x
        e1 = pref1 * (-y / (2 * V1c)).exp()
        e2 = pref2 * (-y / (2 * V2c)).exp()
        phiU = prefU_unit * (-y / (2 * Uc)).exp()
        eU = PQc * phiU
        f = e1 + e2 + eU
        g = e1 / V1c + e2 / V2c + eU / Uc
        d2_phiU = phiU * ((y - Uc) * (y - Uc) / (4 * Uc ** 4) + (Uc - 2 * y) / (2 * Uc ** 3))
        d2_invU_phiU = (phiU / Uc) * ((y - 3 * Uc) * (y - 3 * Uc) / (4 * Uc ** 4) + (3 * Uc - 2 * y) / (2 * Uc ** 3))
        ftt = factor_tt * d2_phiU
        gtt = factor_tt * d2_invU_phiU
        return y * (2 * g * gtt * f - g * g * ftt) / (f * f)

    total = acb(0)
    for a, b in zip(splits[:-1], splits[1:]):
        total += acb.integral(d2q_integrand, C(a), C(b),
                              rel_tol=arb(2) ** (-180), abs_tol=arb(2) ** (-180))
    fin = 2 * total.real

    v1a, Va, Ua, sa = A(v1), A(M), A(U), A(s)
    pa, qa = A(p), A(q)
    alpha = (1 / Ua - 1 / Va) / 2
    pref_tail = (2 * pa * qa * sa * sa / (qa * qa)) * (Va / Ua).sqrt()
    c1 = A(F(15, 2)) / (v1a * Ua ** 3) + A(F(3, 4)) / (v1a * v1a * Ua * Ua)
    c2 = A(2) / (v1a * Ua ** 4) + A(1) / (v1a * v1a * Ua ** 3)
    c3 = A(F(1, 2)) / (v1a * Ua ** 5) + A(F(1, 4)) / (v1a * v1a * Ua ** 4)

    Ra = A(R)
    exp_decay = (-alpha * Ra * Ra / 2).exp()
    sqrt_2pi_over_a = (2 * arb.pi() / alpha).sqrt()
    m1 = (A(1) / alpha) * sqrt_2pi_over_a
    m2 = (A(3) / (alpha * alpha)) * sqrt_2pi_over_a
    m3 = (A(15) / (alpha ** 3)) * sqrt_2pi_over_a
    tail = pref_tail * exp_decay * (c1 * m1 + c2 * m2 + c3 * m3)

    lo = fin.mid() - fin.rad() - (tail.mid() + tail.rad())
    hi = fin.mid() + fin.rad() + (tail.mid() + tail.rad())
    return lo, hi


def arb_splits_for(R):
    base = [F(0), F(1, 8), F(1, 4), F(1, 2), F(1), F(2), F(3), F(4), F(6), F(8),
            F(12), F(16), F(24), F(32), F(48), F(64), F(96), F(128), F(192),
            F(256), F(384), F(500), F(640)]
    pts = [x for x in base if x < F(R)]
    pts.append(F(R))
    return pts


def fmt_arb(lo, hi, digits=18):
    return f"[{lo.str(digits, radius=False)}, {hi.str(digits, radius=False)}]"


def fmt_iv(lo, hi, digits=12):
    return f"[{mpmath.nstr(mpmath.mpf(lo), digits)}, {mpmath.nstr(mpmath.mpf(hi), digits)}]"


def rat(n, d=10**6):
    """Exact rational threshold as a high-precision mpmath / arb value."""
    return mpmath.mpf(n) / mpmath.mpf(d)


def mpf_exact_fraction(x):
    """Exact Fraction value of a finite mpmath mpf."""
    sign, man, exp, bc = x._mpf_
    val = F(man) * (F(2) ** exp)
    return -val if sign else val


def bracket12_mpf(lo, hi):
    """Exact outward-rounded 12-decimal rational bracket [L/1e12, H/1e12]."""
    scale = 10**12
    flo = mpf_exact_fraction(mpmath.mpf(lo))
    fhi = mpf_exact_fraction(mpmath.mpf(hi))
    L = (flo * scale).__floor__()
    H = -((-(fhi * scale)).__floor__())
    assert F(L, scale) <= flo and fhi <= F(H, scale)
    return L, H


def bracket21_arb(lo, hi):
    """Outward-rounded 21-decimal bracket rigorously containing the arb balls."""
    scale = F(10**21)
    flo = F(Decimal(lo.str(60, radius=False)))
    fhi = F(Decimal(hi.str(60, radius=False)))
    buf = F(1, 10**45)
    L = ((flo - buf) * scale).__floor__()
    H = -((-(fhi + buf) * scale).__floor__())
    assert A(F(L, 10**21)) < lo and hi < A(F(H, 10**21))
    return L, H


def bracket12_arb(lo, hi):
    """Outward-rounded 12-decimal bracket rigorously containing the arb balls."""
    scale = F(10**12)
    flo = F(Decimal(lo.str(45, radius=False)))
    fhi = F(Decimal(hi.str(45, radius=False)))
    buf = F(1, 10**30)
    L = ((flo - buf) * scale).__floor__()
    H = -((-(fhi + buf) * scale).__floor__())
    assert A(F(L, 10**12)) < lo and hi < A(F(H, 10**12))
    return L, H


def main():
    t0 = time.time()
    all_ok = True
    print("=" * 78)
    print("DUAL-ENGINE CERTIFIED VERIFIER: ESKENAZIS-GAVALAKIS QUESTION q:fi")
    print("=" * 78)

    # ------------------------------------------------------------------
    # 1. PRIMARY CLAIM: M = 1000, V in {1, 1000} equiprobable
    #    I(S_{1/50}) < I(S_{1/2}) < I(S_0) = I(X_1)
    # ------------------------------------------------------------------
    print("\n[1] PRIMARY CLAIM: M = 1000, p = 1/2 (V in {1,1000} equiprobable)")
    mix1000_00 = two_point_sum_mixture(F(0), F(1000))
    mix1000_02 = two_point_sum_mixture(F(1, 50), F(1000))
    mix1000_50 = two_point_sum_mixture(F(1, 2), F(1000))

    R1000 = F(500)
    sp1000 = arb_splits_for(R1000)
    I1000_00_arb = arb_fisher_enclosure(mix1000_00, sp1000, R1000)
    I1000_02_arb = arb_fisher_enclosure(mix1000_02, sp1000, R1000)
    I1000_50_arb = arb_fisher_enclosure(mix1000_50, sp1000, R1000)

    print("  Engine 2 (flint.arb, acb.integral + Cauchy-Schwarz tail):")
    print("    I(S_0)    =", fmt_arb(*I1000_00_arb))
    print("    I(S_1/2)  =", fmt_arb(*I1000_50_arb))
    print("    I(S_1/50) =", fmt_arb(*I1000_02_arb))
    c_arb_main = (I1000_02_arb[1] < I1000_50_arb[0]) and (I1000_50_arb[1] < I1000_00_arb[0])
    print("    CERTIFIED I(S_1/50) < I(S_1/2) < I(S_0) [Arb]:", c_arb_main)
    all_ok &= c_arb_main

    # Exact 10^-6 rational brackets for Engine 2 (Lean file mirrors these)
    A6 = lambda n: A(n) / A(10**6)
    c_arb_rat = (
        I1000_02_arb[1] <= A6(136542)
        and A6(136542) < A6(161110)
        and A6(161110) <= I1000_50_arb[0]
        and I1000_50_arb[1] <= A6(161111)
        and A6(161111) < A6(415952)
        and A6(415952) <= I1000_00_arb[0]
    )
    print("    RATIONAL BRACKETS [136542/1e6 < 161110/1e6 < 161111/1e6 < 415952/1e6]:", c_arb_rat)
    all_ok &= c_arb_rat

    # Engine 1 (pure mpmath.iv elementary midpoint + Cauchy-Schwarz tail)
    mesh1000 = make_graded_mesh(F(350), fine_end=10, fine_step=F(1, 50))
    I1000_00_iv = iv_fisher_enclosure(mix1000_00, mesh1000, F(350))
    I1000_02_iv = iv_fisher_enclosure(mix1000_02, mesh1000, F(350))
    I1000_50_iv = iv_fisher_enclosure(mix1000_50, mesh1000, F(350))
    print("  Engine 1 (pure mpmath.iv elementary midpoint + Cauchy-Schwarz tail):")
    print("    I(S_0)    =", fmt_iv(*I1000_00_iv))
    print("    I(S_1/2)  =", fmt_iv(*I1000_50_iv))
    print("    I(S_1/50) =", fmt_iv(*I1000_02_iv))
    c_iv_main = (I1000_02_iv[1] < I1000_50_iv[0]) and (I1000_50_iv[1] < I1000_00_iv[0])
    print("    CERTIFIED I(S_1/50) < I(S_1/2) < I(S_0) [mpmath.iv]:", c_iv_main)
    all_ok &= c_iv_main

    # Exact 10^-6 rational brackets for Engine 1 (Lean file mirrors these)
    c_iv_rat = (
        mpmath.mpf(I1000_02_iv[1]) <= rat(138852)
        and rat(138852) < rat(158250)
        and rat(158250) <= mpmath.mpf(I1000_50_iv[0])
        and mpmath.mpf(I1000_50_iv[1]) <= rat(163971)
        and rat(163971) < rat(408791)
        and rat(408791) <= mpmath.mpf(I1000_00_iv[0])
    )
    print("    RATIONAL BRACKETS [138852/1e6 < 158250/1e6 < 163971/1e6 < 408791/1e6]:", c_iv_rat)
    all_ok &= c_iv_rat

    # Cross-engine overlap
    def overlaps_iv_arb(iv_pair, arb_pair):
        alo = mpmath.mpf(arb_pair[0].str(60, radius=False)) - mpmath.mpf("1e-40")
        ahi = mpmath.mpf(arb_pair[1].str(60, radius=False)) + mpmath.mpf("1e-40")
        return (mpmath.mpf(iv_pair[0]) <= ahi) and (alo <= mpmath.mpf(iv_pair[1]))

    ov = all(overlaps_iv_arb(iv, arb) for iv, arb in [
        (I1000_00_iv, I1000_00_arb),
        (I1000_50_iv, I1000_50_arb),
        (I1000_02_iv, I1000_02_arb)])
    print("    Cross-engine overlap (mpmath.iv vs Arb):", ov)
    all_ok &= ov

    # Outward-rounded 12-decimal brackets (exact digits mirrored in lean/)
    print("\n[1b] OUTWARD-ROUNDED 12-DECIMAL BRACKETS (mirrored in Lean 4)")
    e1_brackets = {
        "I(S_0)": bracket12_mpf(*I1000_00_iv),
        "I(S_1/2)": bracket12_mpf(*I1000_50_iv),
        "I(S_1/50)": bracket12_mpf(*I1000_02_iv),
    }
    e2_brackets = {
        "I(S_0)": bracket12_arb(*I1000_00_arb),
        "I(S_1/2)": bracket12_arb(*I1000_50_arb),
        "I(S_1/50)": bracket12_arb(*I1000_02_arb),
    }
    expected_e1 = {
        "I(S_0)": (412804788386, 419100210884),
        "I(S_1/2)": (159805267476, 162415383986),
        "I(S_1/50)": (135463729645, 137617516670),
    }
    expected_e2 = {
        "I(S_0)": (415952548639, 415952548640),
        "I(S_1/2)": (161110463761, 161110463762),
        "I(S_1/50)": (136541592635, 136541592636),
    }
    for name in e1_brackets:
        L, H = e1_brackets[name]
        print(f"  Engine 1 {name}: [{L}, {H}] / 10^12")
    for name in e2_brackets:
        L, H = e2_brackets[name]
        print(f"  Engine 2 {name}: [{L}, {H}] / 10^12")
    c_brackets = (e1_brackets == expected_e1) and (e2_brackets == expected_e2)
    print("  Bracket digits match Lean 4 certificate:", c_brackets)
    all_ok &= c_brackets

    # Exact 10^-6 separation chain in units of 10^-12
    e1_chain = (
        e1_brackets["I(S_1/50)"][1] <= 138852 * 10**6
        and 138852 * 10**6 < 158250 * 10**6
        and 158250 * 10**6 <= e1_brackets["I(S_1/2)"][0]
        and e1_brackets["I(S_1/2)"][1] <= 163971 * 10**6
        and 163971 * 10**6 < 408791 * 10**6
        and 408791 * 10**6 <= e1_brackets["I(S_0)"][0]
    )
    e2_chain = (
        e2_brackets["I(S_1/50)"][1] <= 136542 * 10**6
        and 136542 * 10**6 < 161110 * 10**6
        and 161110 * 10**6 <= e2_brackets["I(S_1/2)"][0]
        and e2_brackets["I(S_1/2)"][1] <= 161111 * 10**6
        and 161111 * 10**6 < 415952 * 10**6
        and 415952 * 10**6 <= e2_brackets["I(S_0)"][0]
    )
    print("  Engine 1 / Engine 2 10^-6 chain verified:", e1_chain, e2_chain)
    all_ok &= (e1_chain and e2_chain)

    # ------------------------------------------------------------------
    # 2. SECOND DERIVATIVE g''(1/2), M = 1000, 100, 2, AND CRITICAL M_*
    # ------------------------------------------------------------------
    print("\n[2] SECOND DERIVATIVE g''(1/2) & CRITICAL THRESHOLD M_*")
    gpp1000 = arb_gpp_half_enclosure(F(1000), splits=sp1000, R=R1000)
    sp200 = arb_splits_for(F(200))
    gpp100 = arb_gpp_half_enclosure(F(100), splits=sp200, R=F(200))
    sp60 = arb_splits_for(F(60))
    gpp2 = arb_gpp_half_enclosure(F(2), splits=sp60, R=F(60))

    print("  M = 1000: g''(1/2) in", fmt_arb(*gpp1000, 22), " (< 0:", gpp1000[1] < 0, ")")
    print("  M =  100: g''(1/2) in", fmt_arb(*gpp100, 22), " (< 0:", gpp100[1] < 0, ")")
    print("  M =    2: g''(1/2) in", fmt_arb(*gpp2, 22), " (> 0:", gpp2[0] > 0, ")")
    c_gpp = (gpp1000[1] < 0) and (gpp100[1] < 0) and (gpp2[0] > 0)
    all_ok &= c_gpp

    # Exact sign thresholds in units of 10^-6 (Lean mirrors these)
    c_gpp_rat = (
        gpp1000[1] < -A6(92977)
        and -A6(92977) < A(0)
        and A(0) < A6(40023)
        and A6(40023) < gpp2[0]
    )
    print("  RATIONAL SIGN BRACKETS [g''_1000 < -92977/1e6 < 0 < 40023/1e6 < g''_2]:", c_gpp_rat)
    all_ok &= c_gpp_rat

    b_gpp1000 = bracket12_arb(*gpp1000)
    b_gpp100 = bracket12_arb(*gpp100)
    b_gpp2 = bracket12_arb(*gpp2)
    expected_gpp = {
        "gpp1000": (-92977924795, -92977924794),
        "gpp100": (-37028496774, -37028496773),
        "gpp2": (40023119529, 40023119530),
    }
    c_gpp_brackets = (
        b_gpp1000 == expected_gpp["gpp1000"]
        and b_gpp100 == expected_gpp["gpp100"]
        and b_gpp2 == expected_gpp["gpp2"]
    )
    print("  g'' outward 12-decimal brackets:",
          f"1000: [{b_gpp1000[0]}, {b_gpp1000[1]}], 100: [{b_gpp100[0]}, {b_gpp100[1]}], 2: [{b_gpp2[0]}, {b_gpp2[1]}] / 10^12")
    print("  g'' bracket digits match Lean 4 certificate:", c_gpp_brackets)
    all_ok &= c_gpp_brackets

    # Finite-difference sanity check for M = 1000
    h = F(1, 10000)
    I_plus = arb_fisher_enclosure(two_point_sum_mixture(F(1, 2) + h, F(1000)), sp1000, R1000)
    fd_gpp = (2 * (I_plus[0] - I1000_50_arb[1])) / (A(h) * A(h))
    print("  Finite-diff check M=1000 (h=1e-4): (2*(I(1/2+h)-I(1/2)))/h^2 ~", fd_gpp.str(10, radius=False))

    # Certified critical sign-change threshold
    # M_lo = 67.3416200057, M_hi = 67.3416203707: g''(1/2; M_lo) > 0, g''(1/2; M_hi) < 0
    M_lo = F(673416200057, 10**10)
    M_hi = F(673416203707, 10**10)
    sp150 = arb_splits_for(F(150))
    gpp_lo = arb_gpp_half_enclosure(M_lo, splits=sp150, R=F(150))
    gpp_hi = arb_gpp_half_enclosure(M_hi, splits=sp150, R=F(150))
    c_mstar = (
        gpp_lo[0] > 0
        and gpp_hi[1] < 0
        and M_lo < M_hi
        and F(2) < M_lo
        and M_hi < F(100)
        and F(100) < F(1000)
    )
    print("  M_* bracket [67.3416200057, 67.3416203707]:")
    print("    g''(1/2; M_lo) in", fmt_arb(*gpp_lo, 14), "( > 0:", gpp_lo[0] > 0, ")")
    print("    g''(1/2; M_hi) in", fmt_arb(*gpp_hi, 14), "( < 0:", gpp_hi[1] < 0, ")")
    print("    CERTIFIED sign change M_* in [67.3416200057, 67.3416203707]:", c_mstar)
    all_ok &= c_mstar

    b_mlo = bracket21_arb(*gpp_lo)
    b_mhi = bracket21_arb(*gpp_hi)
    c_mstar_brackets = (b_mlo == (26798779088, 26798779089)) and (b_mhi == (-570408176768, -570408176767))
    print("    M_* endpoint 21-decimal brackets:",
          f"M_lo: [{b_mlo[0]}, {b_mlo[1]}], M_hi: [{b_mhi[0]}, {b_mhi[1]}] / 10^21")
    print("    M_* bracket digits match Lean 4 certificate:", c_mstar_brackets)
    all_ok &= c_mstar_brackets

    # M = 100: I(S_{3/10}) < I(S_{1/2})
    I100_30 = arb_fisher_enclosure(two_point_sum_mixture(F(3, 10), F(100)), sp200, F(200))
    I100_50 = arb_fisher_enclosure(two_point_sum_mixture(F(1, 2), F(100)), sp200, F(200))
    print("  M = 100: I(S_3/10) =", fmt_arb(*I100_30))
    print("  M = 100: I(S_1/2)  =", fmt_arb(*I100_50))
    c_100 = (I100_30[1] < I100_50[0])
    print("  M = 100 CERTIFIED I(S_3/10) < I(S_1/2):", c_100)
    all_ok &= c_100

    # ------------------------------------------------------------------
    # 3. SMOOTH-PERTURBATION STABILITY CHECK
    # ------------------------------------------------------------------
    print("\n[3] SMOOTH-PERTURBATION STABILITY CHECK (V in {0.99,1.01,999,1001})")
    def spread_mix(t):
        t = F(t)
        vals = [F(99, 100), F(101, 100), F(999), F(1001)]
        ws_single = [F(1, 4)] * 4
        vs, ws = [], []
        for v_a, w_a in zip(vals, ws_single):
            for v_b, w_b in zip(vals, ws_single):
                vs.append(t * v_a + (1 - t) * v_b)
                ws.append(w_a * w_b)
        return build_mixture(vs, ws)

    Isp_02 = arb_fisher_enclosure(spread_mix(F(1, 50)), sp1000, R1000)
    Isp_50 = arb_fisher_enclosure(spread_mix(F(1, 2)), sp1000, R1000)
    c_sp = Isp_02[1] < Isp_50[0]
    print("  Perturbed I(S_1/50) =", fmt_arb(*Isp_02, 12))
    print("  Perturbed I(S_1/2)  =", fmt_arb(*Isp_50, 12))
    print("  Strict inequality persists under perturbation:", c_sp)
    all_ok &= c_sp

    # ------------------------------------------------------------------
    # 4. RED-BEAM CONTROLS (7/7)
    # ------------------------------------------------------------------
    print("\n[4] RED-BEAM CONTROLS")

    # RB1: M = 1 exact Gaussian control (I(S_t) == 1, g''(1/2) == 0)
    I_g_arb = arb_fisher_enclosure(two_point_sum_mixture(F(1, 50), F(1)), sp60, F(60))
    I_g_iv = iv_fisher_enclosure(two_point_sum_mixture(F(1, 50), F(1)),
                                 make_graded_mesh(F(25), fine_end=6, fine_step=F(1, 25)), F(25))
    gpp_g = arb_gpp_half_enclosure(F(1), splits=sp60, R=F(60))
    rb1 = (I_g_arb[0] <= A(1) <= I_g_arb[1]) and (mpmath.mpf(I_g_iv[0]) <= 1 <= mpmath.mpf(I_g_iv[1])) and (gpp_g[0] <= 0 <= gpp_g[1])
    print("  RB1 [M=1 exact N(0,1)]: I==1 (Arb & iv) and g''(1/2)==0:", rb1)
    all_ok &= rb1

    # RB2: Cramer-Rao lower bound 2/1001 < I(S_t); Blachman-Stam & E[1/V_t] upper bounds
    cr_lb = A(F(2, 1001))
    eg_ub_02 = sum(A(w) / A(v) for v, w in mix1000_02.items())
    eg_ub_50 = sum(A(w) / A(v) for v, w in mix1000_50.items())
    rb2 = (
        (cr_lb < I1000_02_arb[0])
        and (cr_lb < I1000_50_arb[0])
        and (A6(136541) < I1000_02_arb[0])
        and (I1000_02_arb[1] < I1000_00_arb[0])
        and (I1000_50_arb[1] < I1000_00_arb[0])
        and (I1000_02_arb[1] < eg_ub_02)
        and (I1000_50_arb[1] < eg_ub_50)
    )
    print(f"  RB2 [Cramer-Rao {float(F(2,1001)):.6f} < 136541/1e6 < I(S_t) < I(X_1) & E[1/V_t]]:", rb2)
    all_ok &= rb2

    # RB3: M = 2 positive control where diagonal STRICTLY WINS
    I2_02 = arb_fisher_enclosure(two_point_sum_mixture(F(1, 50), F(2)), sp60, F(60))
    I2_30 = arb_fisher_enclosure(two_point_sum_mixture(F(3, 10), F(2)), sp60, F(60))
    I2_50 = arb_fisher_enclosure(two_point_sum_mixture(F(1, 2), F(2)), sp60, F(60))
    rb3 = (I2_50[1] < I2_30[0]) and (I2_30[1] < I2_02[0]) and (gpp2[0] > 0)
    print("  RB3 [M=2 diagonal WINS]: I(1/2) < I(3/10) < I(1/50) & g''(1/2) > 0:", rb3)
    print("       I2(1/2) =", fmt_arb(*I2_50, 12), "I2(3/10) =", fmt_arb(*I2_30, 12), "I2(1/50) =", fmt_arb(*I2_02, 12))
    all_ok &= rb3

    # RB4: Symmetry control t = 1/50 vs t = 49/50
    mix1000_98 = two_point_sum_mixture(F(49, 50), F(1000))
    I1000_98_arb = arb_fisher_enclosure(mix1000_98, sp1000, R1000)
    rb4 = (mix1000_02 == mix1000_98) and (I1000_02_arb[0] <= I1000_98_arb[1]) and (I1000_98_arb[0] <= I1000_02_arb[1])
    print("  RB4 [Symmetry t=1/50 vs 49/50]: exact match & overlapping intervals:", rb4)
    all_ok &= rb4

    # RB5: Planted density-normalization corruption MUST BE REJECTED
    corrupt_rejected = 0
    for bad_ws in ([F(49, 100), F(50, 100)], [F(51, 100), F(50, 100)], [F(-1, 2), F(3, 2)]):
        try:
            build_mixture([F(1), F(1000)], bad_ws)
        except ValueError:
            corrupt_rejected += 1

    def check_density_norm(mix, scale=A(1)):
        comps = [(A(v), scale * A(w) / (ARB_SQRT2PI * A(v).sqrt())) for v, w in sorted(mix.items())]
        tot = acb(0)
        for a, b in zip(sp1000[:-1], sp1000[1:]):
            tot += acb.integral(
                lambda x, analytic: sum(pref * (-x * x / (2 * va)).exp() for va, pref in comps),
                C(a), C(b), rel_tol=arb(2) ** (-100), abs_tol=arb(2) ** (-100))
        val = 2 * tot.real
        tail = sum(A(w) * ARB_SQRT2_OVER_PI * (A(v).sqrt() / A(R1000)) * (-A(R1000) ** 2 / (2 * A(v))).exp()
                   for v, w in mix.items())
        lo, hi = val.mid() - val.rad(), val.mid() + val.rad() + tail.mid() + tail.rad()
        return (lo <= A(1) <= hi)

    norm_good = check_density_norm(mix1000_02, scale=A(1))
    norm_bad = check_density_norm(mix1000_02, scale=A(F(999, 1000)))
    rb5 = (corrupt_rejected == 3) and norm_good and (not norm_bad)
    print("  RB5 [Planted normalization corruption rejected & exact norm==1]:", rb5)
    all_ok &= rb5

    # RB6: Planted wrong-direction and wrong-sign claims MUST BE REJECTED
    rb6 = (
        not (I1000_50_arb[1] < I1000_02_arb[0])
        and not (gpp1000[0] > 0)
        and not (gpp100[0] > 0)
        and not (gpp2[1] < 0)
    )
    print("  RB6 [Planted wrong-direction & wrong-sign claims rejected]:", rb6)
    all_ok &= rb6

    # RB7: Degenerate M=1 strict inequality MUST BE REJECTED
    I_g_50 = arb_fisher_enclosure(two_point_sum_mixture(F(1, 2), F(1)), sp60, F(60))
    rb7 = (not (I_g_arb[1] < I_g_50[0])) and (not (I_g_50[1] < I_g_arb[0]))
    print("  RB7 [Degenerate M=1 strict ordering rejected]:", rb7)
    all_ok &= rb7

    print("\n" + "=" * 78)
    print(f"DUAL-ENGINE VERIFICATION: {'ALL PASS' if all_ok else 'FAIL'} (elapsed {time.time() - t0:.2f}s)")
    print("=" * 78)
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
