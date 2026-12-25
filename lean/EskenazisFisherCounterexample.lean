/-
  EskenazisFisherCounterexample.lean
  Standalone zero-Mathlib Lean 4.37.1 kernel formalization accompanying the
  certified disproof of universal/diagonal optimality and Schur-convexity of
  Fisher information for centered Gaussian mixtures.

  Source: A. Eskenazis and L. Gavalakis, "On the entropy and information of
  Gaussian mixtures", Mathematika 70(2) (2024), e12246, DOI 10.1112/mtk.12246,
  arXiv:2308.15997v3, Section 1.1, Question \label{q:fi}.

  Kernel-checked in pure Int/Rat arithmetic:
    1. Exact 4-component mixture algebra for S_t = sqrt(t) X_1 + sqrt(1-t) X_2,
       X = sqrt(V) Z, V in {1, M} equiprobable, t = p/q:
       unit norm p + (q-p) = q and 1^2+7^2 = 50; weights p^2, (q-p)^2,
       p(q-p), p(q-p) summing to q^2 (1/4 each at p=1, q=2); variances
       v1=q, v2=p+(q-p)M, v3=(q-p)+pM, v4=qM; sum 2q(1+M) (mean (1+M)/2,
       independent of p); cleared (50, 49001, 1049, 50000) at t=1/50, M=1000;
       exact swap symmetry t <-> 1-t, coalescence and first-order cancellation
       versus second-order addition at t=1/2.
    2. Exact 4-term cleared Cauchy-Schwarz / Titu inequality for nonnegative
       integer denominators, from the six-square identity
         (sum w_i)(sum a_i^2 prod_{j!=i} w_j) - (sum a_i)^2 prod_j w_j
           = sum_{i<j} (a_i w_j - a_j w_i)^2 prod_{k!=i,j} w_k >= 0,
       certifying the pointwise bound (f_t')^2/f_t <= sum_j w_j (phi_j')^2/phi_j
       underlying the analytic tail estimate.
    3. Exact rational interval-separation and sign certificates for the two
       independent 256-bit engines (mpmath.iv and flint.arb), Cramer-Rao
       2/1001 < 136541/10^6, the sign opposition
       g''_{M=1000}(1/2) < -92977/10^6 < 0 < 40023/10^6 < g''_{M=2}(1/2),
       and the critical sign-change bracket
       67.3416200057 < M_* < 67.3416203707.

  The transcendental integral enclosures themselves are certified by interval
  arithmetic in verify/verify_eskenazis_fisher.py; this file kernel-checks
  every algebraic identity and rational separation chain reported there.
  Zero Mathlib, zero sorry, zero custom axioms, zero native_decide.
-/
import Init.Omega
import Init.Grind

set_option autoImplicit false

namespace EskenazisFisher

/-! ## 1. Exact four-component mixture variance and weight algebra -/

/-- Cleared numerators (common positive denominator `q`) of the four component
variances `v1 = 1`, `v2 = t + (1-t)M`, `v3 = (1-t) + tM`, `v4 = M`
for `t = p/q`. -/
def v1Num (q : Int) : Int := q
def v2Num (p q M : Int) : Int := p + (q - p) * M
def v3Num (p q M : Int) : Int := (q - p) + p * M
def v4Num (q M : Int) : Int := q * M

/-- Sum of the four variance numerators: `2 q (1+M)`. -/
theorem variance_sum_general (p q M : Int) :
    v1Num q + v2Num p q M + v3Num p q M + v4Num q M
      = 2 * q * (1 + M) := by
  unfold v1Num v2Num v3Num v4Num
  grind

/-- Mean variance identity: `(v1+v2+v3+v4)/4 = (1+M)/2`, cleared as
`2(v1+v2+v3+v4) = 4 q (1+M)`. The right-hand side is independent of `p`
(hence independent of `t = p/q`). -/
theorem mean_variance_cleared (p q M : Int) :
    2 * (v1Num q + v2Num p q M + v3Num p q M + v4Num q M)
      = 4 * q * (1 + M) := by
  rw [variance_sum_general p q M]
  grind

/-- Concrete cleared variances at `t = 1/50` (`p = 1`, `q = 50`), `M = 1000`:
`(50, 49001, 1049, 50000)/50`. -/
theorem cleared_variances_t_1_50_M_1000 :
    v1Num 50 = 50
      ∧ v2Num 1 50 1000 = 49001
      ∧ v3Num 1 50 1000 = 1049
      ∧ v4Num 50 1000 = 50000 := by
  decide

/-- Unit-norm condition in rational coordinates:
`t + (1-t) = p/q + (q-p)/q = 1` cleared as `p + (q-p) = q`. -/
theorem unit_norm_t_plus_one_minus_t (p q : Int) :
    p + (q - p) = q := by
  omega

/-- The extremal counterexample unit vector `a = (1/sqrt(50), 7/sqrt(50))`
satisfies `1^2 + 7^2 = 50`. -/
theorem unit_norm_sqrt50 : (1 : Int) * 1 + 7 * 7 = 50 := by
  decide

/-- Cleared weight numerators for `V in {1, M}` equiprobable:
`p^2`, `(q-p)^2`, `p(q-p)`, `p(q-p)` (common denominator `q^2`). -/
def w11 (p : Int) : Int := p * p
def w22 (p q : Int) : Int := (q - p) * (q - p)
def w12 (p q : Int) : Int := p * (q - p)

/-- The four weight numerators sum to `q^2` (weights sum to 1). -/
theorem weights_sum_general (p q : Int) :
    w11 p + w22 p q + w12 p q + w12 p q = q * q := by
  unfold w11 w22 w12
  grind

/-- At `t = 1/2` (`p = 1`, `q = 2`) all four weights equal `1/4`:
each numerator is `1` over `q^2 = 4`, and `1+1+1+1 = 2*2`. -/
theorem weights_half_all_quarter :
    w11 1 = 1
      ∧ w22 1 2 = 1
      ∧ w12 1 2 = 1
      ∧ (1 : Int) + 1 + 1 + 1 = 2 * 2 := by
  decide

/-- Exact `t <-> 1 - t` symmetry (`p <-> q - p`): the two mixed variances
`v2` and `v3` are exchanged while `v1` and `v4` are fixed, so the
four-component mixture is invariant under `t <-> 1-t`. -/
theorem variance_symmetry_swap (p q M : Int) :
    v2Num (q - p) q M = v3Num p q M
      ∧ v3Num (q - p) q M = v2Num p q M
      ∧ v1Num q = v1Num q
      ∧ v4Num q M = v4Num q M := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · unfold v2Num v3Num
    grind
  · unfold v3Num v2Num
    grind

/-- At `t = 1/2` (`p = 1`, `q = 2`) both moving variances coalesce to
`U = (1+M)/2`, cleared as `v2Num 1 2 M = v3Num 1 2 M = 1 + M` over `2`. -/
theorem midpoint_variances_equal (M : Int) :
    v2Num 1 2 M = v3Num 1 2 M
      ∧ v2Num 1 2 M = 1 + M := by
  constructor
  · unfold v2Num v3Num
    grind
  · unfold v2Num
    grind

/-- Slopes `dv2/dt = 1 - M`, `dv3/dt = M - 1` are opposite. -/
def dv2 (M : Int) : Int := 1 - M
def dv3 (M : Int) : Int := M - 1

theorem mixed_slopes_sum_zero (M : Int) : dv2 M + dv3 M = 0 := by
  unfold dv2 dv3
  omega

/-- First-order cancellation at the symmetric point `t = 1/2`:
for any derivative factor `d` (value of `d_v` of the common component),
the two moving-component contributions with opposite slopes cancel. -/
theorem midpoint_first_order_cancellation (M d : Int) :
    (M - 1) * d + (1 - M) * d = 0 := by
  grind

/-- Second-order moving-component contributions ADD rather than cancel,
because both slopes square to `(M-1)^2`. -/
theorem midpoint_second_order_adds (M d2 : Int) :
    (M - 1) * (M - 1) * d2 + (1 - M) * (1 - M) * d2
      = 2 * (M - 1) * (M - 1) * d2 := by
  grind

/-- At `p = 1/2` the two mixed components have equal weight `p(q-p)/q^2 = 1/4`
and squared slopes `(M-1)^2`; their combined second-order weight is
`2 p (q-p) (M-1)^2` (over `q^2`). -/
theorem moving_weights_second_order (p q M : Int) :
    p * (q - p) * ((M - 1) * (M - 1))
        + (q - p) * p * ((1 - M) * (1 - M))
      = 2 * (p * (q - p)) * ((M - 1) * (M - 1)) := by
  grind

/-! ## 2. Exact four-term cleared Cauchy-Schwarz / Titu inequality -/

/-- Exact six-square defect for the four-term cleared Cauchy-Schwarz
(Titu / Sedrakyan) inequality:
`(sum w_i)(sum a_i^2 prod_{j!=i} w_j) - (sum a_i)^2 prod_j w_j`
equals the sum of the six nonnegative terms below. -/
def tituRHS (a1 a2 a3 a4 w1 w2 w3 w4 : Int) : Int :=
  (a1 * w2 - a2 * w1) * (a1 * w2 - a2 * w1) * (w3 * w4)
  + (a1 * w3 - a3 * w1) * (a1 * w3 - a3 * w1) * (w2 * w4)
  + (a1 * w4 - a4 * w1) * (a1 * w4 - a4 * w1) * (w2 * w3)
  + (a2 * w3 - a3 * w2) * (a2 * w3 - a3 * w2) * (w1 * w4)
  + (a2 * w4 - a4 * w2) * (a2 * w4 - a4 * w2) * (w1 * w3)
  + (a3 * w4 - a4 * w3) * (a3 * w4 - a4 * w3) * (w1 * w2)

/-- Every integer square is nonnegative. -/
theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hnx : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by grind
    rw [heq]
    exact Int.mul_nonneg hnx hnx

/-- Exact polynomial identity behind the four-term cleared
Cauchy-Schwarz / Titu inequality. -/
theorem titu4_six_squares (a1 a2 a3 a4 w1 w2 w3 w4 : Int) :
    (w1 + w2 + w3 + w4)
        * (a1 * a1 * (w2 * w3 * w4) + a2 * a2 * (w1 * w3 * w4)
           + a3 * a3 * (w1 * w2 * w4) + a4 * a4 * (w1 * w2 * w3))
      - (a1 + a2 + a3 + a4) * (a1 + a2 + a3 + a4) * (w1 * w2 * w3 * w4)
      = tituRHS a1 a2 a3 a4 w1 w2 w3 w4 := by
  unfold tituRHS
  grind

/-- Main four-term cleared Cauchy-Schwarz / Titu inequality: for positive
integer denominators `w_i`, `(sum a_i)^2 prod_j w_j <=
(sum w_i)(sum a_i^2 prod_{j!=i} w_j)`. Equivalently
`(sum a_i)^2 / (sum w_i) <= sum a_i^2 / w_i`. -/
theorem titu4_inequality (a1 a2 a3 a4 w1 w2 w3 w4 : Int)
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (h4 : 0 ≤ w4) :
    (a1 + a2 + a3 + a4) * (a1 + a2 + a3 + a4) * (w1 * w2 * w3 * w4)
      ≤ (w1 + w2 + w3 + w4)
          * (a1 * a1 * (w2 * w3 * w4) + a2 * a2 * (w1 * w3 * w4)
             + a3 * a3 * (w1 * w2 * w4) + a4 * a4 * (w1 * w2 * w3)) := by
  have hid := titu4_six_squares a1 a2 a3 a4 w1 w2 w3 w4
  have hsq1 : 0 ≤ (a1 * w2 - a2 * w1) * (a1 * w2 - a2 * w1) := sq_nonneg_int _
  have hsq2 : 0 ≤ (a1 * w3 - a3 * w1) * (a1 * w3 - a3 * w1) := sq_nonneg_int _
  have hsq3 : 0 ≤ (a1 * w4 - a4 * w1) * (a1 * w4 - a4 * w1) := sq_nonneg_int _
  have hsq4 : 0 ≤ (a2 * w3 - a3 * w2) * (a2 * w3 - a3 * w2) := sq_nonneg_int _
  have hsq5 : 0 ≤ (a2 * w4 - a4 * w2) * (a2 * w4 - a4 * w2) := sq_nonneg_int _
  have hsq6 : 0 ≤ (a3 * w4 - a4 * w3) * (a3 * w4 - a4 * w3) := sq_nonneg_int _
  have hp1 : 0 ≤ (a1 * w2 - a2 * w1) * (a1 * w2 - a2 * w1) * (w3 * w4) :=
    Int.mul_nonneg hsq1 (Int.mul_nonneg h3 h4)
  have hp2 : 0 ≤ (a1 * w3 - a3 * w1) * (a1 * w3 - a3 * w1) * (w2 * w4) :=
    Int.mul_nonneg hsq2 (Int.mul_nonneg h2 h4)
  have hp3 : 0 ≤ (a1 * w4 - a4 * w1) * (a1 * w4 - a4 * w1) * (w2 * w3) :=
    Int.mul_nonneg hsq3 (Int.mul_nonneg h2 h3)
  have hp4 : 0 ≤ (a2 * w3 - a3 * w2) * (a2 * w3 - a3 * w2) * (w1 * w4) :=
    Int.mul_nonneg hsq4 (Int.mul_nonneg h1 h4)
  have hp5 : 0 ≤ (a2 * w4 - a4 * w2) * (a2 * w4 - a4 * w2) * (w1 * w3) :=
    Int.mul_nonneg hsq5 (Int.mul_nonneg h1 h3)
  have hp6 : 0 ≤ (a3 * w4 - a4 * w3) * (a3 * w4 - a4 * w3) * (w1 * w2) :=
    Int.mul_nonneg hsq6 (Int.mul_nonneg h1 h2)
  have hsum : 0 ≤ tituRHS a1 a2 a3 a4 w1 w2 w3 w4 := by
    unfold tituRHS
    exact Int.add_nonneg
      (Int.add_nonneg
        (Int.add_nonneg
          (Int.add_nonneg
            (Int.add_nonneg hp1 hp2) hp3) hp4) hp5) hp6
  have hnonneg : 0 ≤ (w1 + w2 + w3 + w4)
        * (a1 * a1 * (w2 * w3 * w4) + a2 * a2 * (w1 * w3 * w4)
           + a3 * a3 * (w1 * w2 * w4) + a4 * a4 * (w1 * w2 * w3))
      - (a1 + a2 + a3 + a4) * (a1 + a2 + a3 + a4) * (w1 * w2 * w3 * w4) := by
    rw [hid]
    exact hsum
  omega

/-- Equal-weight corollary (`w_i = 1`): `(sum a_i)^2 <= 4 sum a_i^2`. -/
theorem titu4_equal_weights (a1 a2 a3 a4 : Int) :
    (a1 + a2 + a3 + a4) * (a1 + a2 + a3 + a4)
      ≤ 4 * (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4) := by
  have h := titu4_inequality a1 a2 a3 a4 1 1 1 1 (by decide) (by decide) (by decide) (by decide)
  grind

/-! ## 3. Exact rational interval-separation and sign certificates -/

/-- Rational `n / 10^6`. -/
def micro (n : Int) : Rat := (n : Rat) / 1000000

/-- Rational `n / 10^12`. -/
def pico (n : Int) : Rat := (n : Rat) / 1000000000000

/-- Outward-rounded 12-decimal Engine 1 (`mpmath.iv`) enclosures for
`M = 1000`, `p = 1/2` (digits checked by verify/verify_eskenazis_fisher.py). -/
def e1_I0_lo : Rat := pico 412804788386
def e1_I0_hi : Rat := pico 419100210884
def e1_Ihalf_lo : Rat := pico 159805267476
def e1_Ihalf_hi : Rat := pico 162415383986
def e1_I50th_lo : Rat := pico 135463729645
def e1_I50th_hi : Rat := pico 137617516670

/-- Engine 1 rational separation:
`I(S_{1/50}) <= 138852/10^6 < 158250/10^6 <= I(S_{1/2}) <= 163971/10^6
< 408791/10^6 <= I(S_0)`, together with the 12-decimal bracket order. -/
theorem engine1_interval_separation :
    e1_I50th_lo ≤ e1_I50th_hi
      ∧ e1_I50th_hi ≤ micro 138852
      ∧ micro 138852 < micro 158250
      ∧ micro 158250 ≤ e1_Ihalf_lo
      ∧ e1_Ihalf_hi ≤ micro 163971
      ∧ micro 163971 < micro 408791
      ∧ micro 408791 ≤ e1_I0_lo
      ∧ e1_I0_lo ≤ e1_I0_hi := by
  unfold e1_I50th_lo e1_I50th_hi e1_Ihalf_lo e1_Ihalf_hi e1_I0_lo e1_I0_hi micro pico
  grind

/-- Outward-rounded 12-decimal Engine 2 (`flint.arb`) enclosures for
`M = 1000`, `p = 1/2`. -/
def e2_I0_lo : Rat := pico 415952548639
def e2_I0_hi : Rat := pico 415952548640
def e2_Ihalf_lo : Rat := pico 161110463761
def e2_Ihalf_hi : Rat := pico 161110463762
def e2_I50th_lo : Rat := pico 136541592635
def e2_I50th_hi : Rat := pico 136541592636

/-- Engine 2 rational separation:
`I(S_{1/50}) <= 136542/10^6 < 161110/10^6 <= I(S_{1/2}) <= 161111/10^6
< 415952/10^6 <= I(S_0)`. -/
theorem engine2_interval_separation :
    e2_I50th_lo ≤ e2_I50th_hi
      ∧ e2_I50th_hi ≤ micro 136542
      ∧ micro 136542 < micro 161110
      ∧ micro 161110 ≤ e2_Ihalf_lo
      ∧ e2_Ihalf_hi ≤ micro 161111
      ∧ micro 161111 < micro 415952
      ∧ micro 415952 ≤ e2_I0_lo
      ∧ e2_I0_lo ≤ e2_I0_hi := by
  unfold e2_I50th_lo e2_I50th_hi e2_Ihalf_lo e2_Ihalf_hi e2_I0_lo e2_I0_hi micro pico
  grind

/-- Cramer-Rao lower bound `2/1001 < 136541/10^6` (and hence below both
certified `I(S_{1/50})` and `I(S_{1/2})`). -/
theorem cramer_rao_bracket :
    (2 : Rat) / 1001 < micro 136541 := by
  unfold micro
  grind

/-- Outward-rounded 12-decimal sign brackets for `g''(1/2)`:
`g''_{M=1000}` upper endpoint, `g''_{M=100}` upper endpoint, and
`g''_{M=2}` lower endpoint (digits checked by the verifier). -/
def gpp1000_hi : Rat := -pico 92977924794
def gpp100_hi : Rat := -pico 37028496773
def gpp2_lo : Rat := pico 40023119529

/-- Strict sign opposition:
`g''_{M=1000}(1/2) < -92977/10^6 < 0 < 40023/10^6 < g''_{M=2}(1/2)`,
and `g''_{M=100}(1/2) < 0`. -/
theorem gpp_sign_opposition :
    gpp1000_hi < -micro 92977
      ∧ -micro 92977 < 0
      ∧ (0 : Rat) < micro 40023
      ∧ micro 40023 < gpp2_lo
      ∧ gpp100_hi < 0 := by
  unfold gpp1000_hi gpp100_hi gpp2_lo micro pico
  grind

/-- Critical sign-change bracket: `2 < 67.3416200057 < 67.3416203707 < 100`
(the verifier certifies `g''(1/2; 67.3416200057) > 0` and
`g''(1/2; 67.3416203707) < 0`). -/
def mStarLo : Rat := (673416200057 : Rat) / 10000000000
def mStarHi : Rat := (673416203707 : Rat) / 10000000000

theorem mstar_bracket :
    (2 : Rat) < mStarLo
      ∧ mStarLo < mStarHi
      ∧ mStarHi < 100
      ∧ mStarHi < 1000 := by
  unfold mStarLo mStarHi
  grind

/-- Outward-rounded 21-decimal values at the `M_*` endpoints:
`g''(1/2; 67.3416200057) >= 26798779088/10^21 > 0` and
`g''(1/2; 67.3416203707) <= -570408176767/10^21 < 0`. -/
def gppMlo_lo : Rat := (26798779088 : Rat) / 1000000000000000000000
def gppMhi_hi : Rat := -(570408176767 : Rat) / 1000000000000000000000

theorem mstar_endpoint_signs :
    (0 : Rat) < gppMlo_lo
      ∧ gppMhi_hi < 0
      ∧ gppMhi_hi < gppMlo_lo := by
  unfold gppMlo_lo gppMhi_hi
  grind

end EskenazisFisher
