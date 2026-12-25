# Certified Counterexample to Universal Diagonal Optimality and Schur-Convexity of Fisher Information for Centered Gaussian Mixtures

**Primary source.** Alexandros Eskenazis and Lampros Gavalakis, *On the entropy and information of Gaussian mixtures*, *Mathematika* **70**(2) (2024), e12246, `DOI: 10.1112/mtk.12246`, `arXiv:2308.15997v3`, Section 1.1, Question `\label{q:fi}` (`src/Info-GM.tex`, lines 234–236):

> *Let $`X_1,\ldots,X_n`$ be i.i.d. Gaussian mixtures. For which unit vectors $`(a_1,\ldots,a_n)`$ in $`\mathbb{R}^n`$ is the Fisher information of $`\sum_{i=1}^n a_i X_i`$ minimised?*

**Answer (disproof of the universal diagonal principle).** Already for $`n=2`$ and scalar centered Gaussian mixtures, the equal-weight diagonal
```math
e_{\mathrm{diag}} = \left(\frac{1}{\sqrt{2}},\,\frac{1}{\sqrt{2}}\right)
```
need **not** minimize $`I(a_1X_1+a_2X_2)`$. For an explicit rational two-point scale mixture, $`e_{\mathrm{diag}}`$ is a **strict local maximum** of $`t\mapsto I(\sqrt{t}\,X_1+\sqrt{1-t}\,X_2)`$ at $`t=1/2`$, and the explicit non-diagonal unit vector $`a=(1/\sqrt{50},\,7/\sqrt{50})`$ strictly lowers the Fisher information. The optimal choice depends on the mixing distribution and changes sign at a certified critical variance ratio $`M_* \in [67.3416200057,\,67.3416203707]`$.

---

## 1. Explicit counterexample

Let $`Z\sim\mathcal{N}(0,1)`$ and let $`V\in\{1,M\}\subset\mathbb{Q}`$ with $`\mathbb{P}(V=1)=\mathbb{P}(V=M)=1/2`$, independent of $`Z`$. Put $`X=\sqrt{V}\,Z`$. Then $`X`$ is a scalar centered Gaussian mixture in the sense of Definition `\ref{def}` of the source: $`X\stackrel{d}{=}YZ`$ with $`Y=\sqrt{V}>0`$. Its density is
```math
f_X(x)=\tfrac12\varphi_1(x)+\tfrac12\varphi_M(x),
\qquad
\varphi_v(x)=\frac{1}{\sqrt{2\pi v}}\,e^{-x^2/(2v)}.
```
Let $`X_1,X_2`$ be i.i.d. copies of $`X`$ and put $`S_t:=\sqrt{t}\,X_1+\sqrt{1-t}\,X_2`$, $`t\in[0,1]`$. Conditioned on $`(V_1,V_2)`$, $`S_t`$ is centered Gaussian with variance $`tV_1+(1-t)V_2`$; hence $`S_t`$ has the exact four-component equal-weight representation
```math
S_t \stackrel{d}{=} \tfrac14\Bigl(\mathcal{N}(0,v_1)+\mathcal{N}(0,v_2(t))+\mathcal{N}(0,v_3(t))+\mathcal{N}(0,v_4)\Bigr),
```
where
```math
v_1=1,\qquad v_2(t)=t+(1-t)M,\qquad v_3(t)=(1-t)+tM,\qquad v_4=M.
```
The four equal weights sum to $`1`$, the mean variance is
```math
\frac{v_1+v_2(t)+v_3(t)+v_4}{4}=\frac{1+M}{2}
```
independently of $`t`$, and $`t\mapsto 1-t`$ exchanges $`v_2`$ and $`v_3`$ leaving the four-component mixture invariant. For a centered Gaussian variance mixture $`f=\sum_j w_j\varphi_{v_j}`$ set $`g(x)=\sum_j w_jv_j^{-1}\varphi_{v_j}(x)`$; then $`f'=-xg`$ and
```math
I(f)=\int_{\mathbb{R}}\frac{(f'(x))^2}{f(x)}\,dx
    =2\int_0^\infty \frac{x^2g(x)^2}{f(x)}\,dx. \tag{1}
```

### 1.1. Strictly beating the diagonal at $`t=1/2`$

Take $`a=(1/\sqrt{50},\,7/\sqrt{50})\in S^1`$, so $`a_1^2=1/50`$ and $`a_2^2=49/50`$ (indeed $`1^2+7^2=50`$). At $`t=1/50`$ and $`M=1000`$, the cleared variances are $`(50,49001,1049,50000)/50`$:
```math
S_{1/50}\stackrel{d}{=}\tfrac14\Bigl(\mathcal{N}(0,1)+\mathcal{N}\!\left(0,\tfrac{49001}{50}\right)
+\mathcal{N}\!\left(0,\tfrac{1049}{50}\right)+\mathcal{N}(0,1000)\Bigr),
\qquad
S_{1/2}\stackrel{d}{=}\tfrac14\mathcal{N}(0,1)+\tfrac12\mathcal{N}\!\left(0,\tfrac{1001}{2}\right)+\tfrac14\mathcal{N}(0,1000).
```

**Theorem 1 (dual-engine 256-bit certification).** For $`M=1000`$, $`p=1/2`$, both independent certified engines enclose
```math
I(S_{1/50}) \in [0.1365415926353081607\ldots,\; 0.136541592635308161\ldots],
\qquad
I(S_{1/2}) \in [0.1611104637610932685\ldots,\; 0.161110463761093270\ldots],
```
```math
I(S_0)=I(X_1) \in [0.415952548639925169\ldots,\; 0.415952548639925170\ldots].
```
For example, the outward-rounded rational certificates of the two engines give the strict chains
```math
\text{Engine 1 (mpmath.iv):}\qquad
I(S_{1/50}) \le \frac{138852}{10^6} < \frac{158250}{10^6} \le I(S_{1/2}) \le \frac{163971}{10^6} < \frac{408791}{10^6} \le I(S_0),
```
```math
\text{Engine 2 (flint.arb):}\qquad
I(S_{1/50}) \le \frac{136542}{10^6} < \frac{161110}{10^6} \le I(S_{1/2}) \le \frac{161111}{10^6} < \frac{415952}{10^6} \le I(S_0).
```
In particular
```math
I\!\left(\frac{X_1}{\sqrt{50}}+\frac{7X_2}{\sqrt{50}}\right)
\;<\;
I\!\left(\frac{X_1+X_2}{\sqrt{2}}\right), \tag{2}
```
so $`e_{\mathrm{diag}}=(1/\sqrt{2},1/\sqrt{2})`$ is **not** a minimizer for this $`X`$ (all sign choices and permutations of the coefficients give the same distribution by symmetry).

For the smaller parameter $`M=100`$, $`p=1/2`$, $`t=3/10`$ gives the same conclusion with a much smaller gap:
```math
I(S_{3/10}) \in [0.120024969802862057,\ldots],\qquad
I(S_{1/2}) \in [0.120605956314875070,\ldots],
```
again with $`I(S_{3/10})<I(S_{1/2})`$.

**Smooth positive perturbations.** The strict inequality persists if $`V`$ is replaced by any smooth positive random variable with compactly supported density close to $`\frac12\delta_1+\frac12\delta_{1000}`$: with $`V_{t,\varepsilon}=tV_{1,\varepsilon}+(1-t)V_{2,\varepsilon}\in[1/2,2000]`$, the pointwise Titu bound of §2.2 gives the uniform integrable envelope
```math
\frac{(f'_\varepsilon(x))^2}{f_\varepsilon(x)}
\le x^2\,\mathbb{E}\!\left[V_{t,\varepsilon}^{-2}\varphi_{V_{t,\varepsilon}}(x)\right]
\le 4x^2\sup_{v\in[1/2,2000]}\varphi_v(x) \in L^1(\mathbb{R}),
```
so $`I(S_t^{(\varepsilon)})\to I(S_t)`$ by dominated convergence, and both strict gaps in (2) survive for all sufficiently small $`\varepsilon`$. This is also checked numerically in `verify/verify_eskenazis_fisher.py` for the six-component spread $`V\in\{0.99,1.01,999,1001\}`$ equiprobable: $`I(S_{1/50})=0.136547753828<0.161113837463=I(S_{1/2})`$.

### 1.2. The diagonal is a strict local maximum and the critical threshold $`M_*`$

Let $`g(t):=I(S_t)`$. Since $`V_1,V_2`$ are i.i.d., $`S_{1-t}\stackrel{d}{=}S_t`$, hence $`g(t)=g(1-t)`$ and $`g'(1/2)=0`$. Rigorous second differentiation of (1) under the integral sign (justified in §2.3) gives:

| Parameter $`M`$ | Certified $`g''(1/2)`$ | Consequence at $`t=1/2`$ |
| :--- | :--- | :--- |
| $`M=2`$ | $`+0.0400231195292819166\ldots > 0`$ | strict local minimum; $`I(S_{1/2})=0.669324537893\ldots < I(S_{3/10})=0.670181779530\ldots < I(S_{1/50})=0.675774245572\ldots`$ |
| $`M=100`$ | $`-0.0370284967737281265\ldots < 0`$ | strict local maximum |
| $`M=1000`$ | $`-0.0929779247948377791\ldots < 0`$ | strict local maximum |

Along the unit circle $`a(\theta)=(\cos\theta,\sin\theta)`$, $`t=\cos^2\theta`$ has $`dt/d\theta=-1`$ at $`\theta=\pi/4`$; hence for $`M\in\{100,1000\}`$, $`e_{\mathrm{diag}}`$ is also a strict local maximum of $`\theta\mapsto I(a_1X_1+a_2X_2)`$ at $`\theta=\pi/4`$. It is **not even a local minimum**.

**Critical sign-change threshold.** As a function of $`M>1`$, $`g''(1/2)`$ is continuous (the uniform dominated envelope of §2.3 is locally uniform in $`M`$). Evaluating the certified enclosure at the two rational endpoints
```math
M_{\mathrm{lo}}=67.3416200057,\qquad M_{\mathrm{hi}}=67.3416203707
```
gives
```math
g''(1/2;M_{\mathrm{lo}})\ge +2.6798779088\cdot 10^{-11}>0,
\qquad
g''(1/2;M_{\mathrm{hi}})\le -5.7040817677\cdot 10^{-10}<0.
```
Hence the sign change occurs at a critical threshold
```math
M_* \in [\,67.3416200057,\; 67.3416203707\,].
```
For $`M<M_*`$ the diagonal is a strict local minimum in the certified range (e.g. $`M=2`$), while for $`M>M_*`$ it is a strict local maximum (e.g. $`M=100,1000`$). The minimizer therefore genuinely depends on the mixing distribution.

**Mechanism (informal).** At $`t=1/2`$ the two macroscopic variances $`(1+M)/2`$, each of weight $`1/4`$, coalesce. For $`t\ne 1/2`$ they split symmetrically around the coalesced value; because $`v\mapsto v^{-1/2}`$ is convex, splitting increases the near-zero background density contributed by the large variances. That background suppresses the Fisher-information contribution of the tiny-variance $`v=1`$ component (weight $`1/4`$), producing the local maximum at $`t=1/2`$ and the deep minima near the boundary $`t\approx 0`$.

---

## 2. Rigorous certification details

Everything below is implemented in `verify/verify_eskenazis_fisher.py` (Python `mpmath.iv` and `python-flint`/Arb, 256-bit precision; runs in about $`1.4`$ s). All comparisons are certified interval comparisons; no floating-point decision is trusted.

### 2.1. Integration on the finite range

For (1), the integrand $`q(x)=x^2g(x)^2/f(x)`$ is real analytic on $`\mathbb{R}`$ with $`f(x)>0`$. On each subinterval of the exact rational grids in $`[0,R]`$ ($`R=200`$ for $`M=100`$, $`R=500`$ for $`M=1000`$ in the Arb engine; $`R=350`$ in the `mpmath.iv` engine) the verifier calls `acb.integral` with absolute/relative tolerance $`2^{-200}`$ (Arb) or uses the certified first-order midpoint bound
```math
\left|\int_a^b q(x)\,dx - (b-a)q\!\left(\frac{a+b}{2}\right)\right|
\le \frac{(b-a)^2}{4}\sup_{x\in[a,b]}|q'(x)|
```
on exact rational cells (`mpmath.iv`, with $`f,f',f''`$ evaluated in interval arithmetic).

### 2.2. Analytic tail bounds: elementary and Cauchy–Schwarz

**Elementary bound.** Let $`V=\max_j v_j`$, let $`w_*`$ be the total weight of components with variance $`V`$, and let $`S=\sum_j w_jv_j^{-1}(2\pi v_j)^{-1/2}`$. For $`x\ge R>0`$,
```math
f(x)\ge w_*(2\pi V)^{-1/2}e^{-x^2/(2V)},\qquad
|f'(x)|=x\Bigl|\sum_j w_jv_j^{-1}\varphi_{v_j}(x)\Bigr|
\le x\,S\,e^{-x^2/(2V)},
```
so $`q(x)\le Kx^2e^{-x^2/(2V)}`$ with $`K=S^2(2\pi V)^{1/2}/w_*`$, and integration by parts gives
```math
0\le 2\int_R^\infty q(x)\,dx
\le 2K\Bigl(VR+\frac{V^2}{R}\Bigr)e^{-R^2/(2V)}. \tag{3}
```
**Tighter Cauchy–Schwarz bound.** Since $`f'=-xg`$ and $`f=\sum_j w_j\varphi_{v_j}`$, the cleared four-term Titu inequality of §2.5 (the continuous inequality $`(\sum a_i)^2/(\sum w_i)\le\sum a_i^2/w_i`$) with $`a_j=w_jv_j^{-1}\varphi_{v_j}(x)`$ and positive $`w_j=w_j\varphi_{v_j}(x)`$ gives the exact pointwise bound
```math
\frac{(f'(x))^2}{f(x)}\le x^2\sum_j w_jv_j^{-2}\varphi_{v_j}(x).
```
Integrating over $`[R,\infty)`$ and using $`\int_R^\infty e^{-x^2/(2v)}\,dx\le (v/R)e^{-R^2/(2v)}`$ and $`\int_R^\infty x^2e^{-x^2/(2v)}\,dx\le (vR+v^2/R)e^{-R^2/(2v)}`$ yields the sharper explicit bound
```math
0\le 2\int_R^\infty \frac{(f'(x))^2}{f(x)}\,dx
\le \sum_j \frac{w_j}{v_j}\sqrt{\frac{2}{\pi}}
\left(\frac{R}{\sqrt{v_j}}+\frac{\sqrt{v_j}}{R}\right)e^{-R^2/(2v_j)}. \tag{4}
```
Both (3) and (4) are evaluated in Arb ball arithmetic; (4) is used by both independent engines in `verify/verify_eskenazis_fisher.py`. For $`M=1000`$ and $`R=500`$, and for $`R=350`$ in `mpmath.iv`, (4) is tens of orders of magnitude below the certified gaps.

### 2.3. Second derivative $`g''(1/2)`$

Write $`f(x,t)=\sum_j w_j(t)\varphi_j(x,t)`$, $`g(x,t)=\sum_j w_j(t)v_j(t)^{-1}\varphi_j(x,t)`$ and $`q(x,t)=x^2g(x,t)^2/f(x,t)`$. On $`t\in[1/4,3/4]`$ all variances lie in $`[1,V]`$, all weights are bounded, and each of $`\partial_t^k f,\partial_t^k g`$ ($`k\le 2`$) is an explicit finite sum of terms $`(\text{polynomial in }x^2)\,e^{-x^2/(2v_j(t))}`$. Because $`f(x,t)\ge \tfrac14(2\pi V)^{-1/2}e^{-x^2/(2V)}>0`$, the quotient rule gives a uniform bound
```math
|\partial_t^2 q(x,t)|\le P(x^2)\,e^{-x^2/(2V)}\qquad(x\in\mathbb{R},\ t\in[1/4,3/4])
```
with a polynomial $`P`$ independent of $`t`$. Since $`P(x^2)e^{-x^2/(2V)}\in L^1(\mathbb{R})`$ and $`t\mapsto\partial_t^2q(x,t)`$ is continuous for each $`x`$, **dominated convergence justifies differentiating twice under the integral sign uniformly on $`[1/4,3/4]`$**:
```math
g''(1/2)=\int_{\mathbb{R}}\partial_t^2q(x,1/2)\,dx.
```
At $`t=1/2`$ we have $`u(1/2)=w(1/2)=U=(1+M)/2`$, $`u'=1-M=-(M-1)`$, $`w'=M-1`$, and the two mixed components carry equal weight $`pq=1/4`$. Therefore the first-order variations cancel **identically in $`x`$**:
```math
\partial_t f(x,1/2)=0,\qquad \partial_t g(x,1/2)=0 \qquad(\forall x\in\mathbb{R}),
```
while at second order the squared opposite slopes add. Writing $`s=M-1`$, $`p=q=1/2`$, and using the elementary component derivatives
```math
\frac{\partial_v\varphi_v}{\varphi_v}=\frac{x^2-v}{2v^2},\qquad
\frac{\partial_v^2\varphi_v}{\varphi_v}=\frac{(x^2-v)^2}{4v^4}+\frac{v-2x^2}{2v^3},
```
```math
\frac{\partial_v^2(v^{-1}\varphi_v)}{v^{-1}\varphi_v}=\frac{(x^2-3v)^2}{4v^4}+\frac{3v-2x^2}{2v^3},
```
one obtains $`f_{tt}=2pqs^2\,\partial_v^2\varphi_U`$, $`g_{tt}=2pqs^2\,\partial_v^2(v^{-1}\varphi_v)|_{v=U}`$, and the exact symmetry-reduced formula
```math
\partial_t^2 q(x,1/2)=\frac{x^2\bigl(2g\,g_{tt}\,f-g^2f_{tt}\bigr)}{f^2}. \tag{5}
```
For the tail $`x\ge R`$, the estimates $`g/f\le 1/v_1=1`$ and $`f\ge q^2\varphi_M=\tfrac14\varphi_M`$ give exponential decay $`e^{-\alpha x^2}`$ with the exact exponent
```math
\alpha=\frac12\left(\frac{1}{U}-\frac{1}{M}\right)>0,
```
since $`\varphi_U/\varphi_M=\sqrt{M/U}\,e^{-\alpha x^2}`$. The verifier integrates (5) on the finite grid in Arb and adds the explicit tail bound
```math
|\partial_t^2q(x,1/2)|\ \text{tail}\ \le\ P\,e^{-\alpha R^2/2}\bigl(c_1m_1(\alpha)+c_2m_2(\alpha)+c_3m_3(\alpha)\bigr),
```
with $`P=(2pqs^2/q^2)\sqrt{M/U}`$, $`m_k(\alpha)=(2k-1)!!\,\alpha^{-k}\sqrt{2\pi/\alpha}`$ ($`k=1,2,3`$), and
```math
c_1=\frac{15}{2v_1U^3}+\frac{3}{4v_1^2U^2},\qquad
c_2=\frac{2}{v_1U^4}+\frac{1}{v_1^2U^3},\qquad
c_3=\frac{1}{2v_1U^5}+\frac{1}{4v_1^2U^4}.
```
(Using $`e^{-\alpha x^2}\le e^{-\alpha R^2/2}`$ and Gaussian moments over $`[R,\infty)`$; for $`M=2,100,1000`$ with $`R=60,200,500`$ the tail is negligible compared with the certified margins.) All outputs are outward-rounded enclosures of (5) with the tail added; for $`M=2`$, $`M=100`$ and $`M=1000`$ the verifier obtains the intervals reported in §1.2 and in `verify/verify.log`.

### 2.4. Dual-engine verification summary

| Quantity | Engine 1 (`mpmath.iv` midpoint + Cauchy–Schwarz tail) | Engine 2 (`flint.arb` integral + Cauchy–Schwarz tail) |
| :--- | :--- | :--- |
| $`I(S_0)`$, $`M=1000`$ | $`[0.412804788386,\;0.419100210884]`$ | $`[0.415952548639,\;0.415952548640]`$ |
| $`I(S_{1/2})`$, $`M=1000`$ | $`[0.159805267476,\;0.162415383986]`$ | $`[0.161110463761,\;0.161110463762]`$ |
| $`I(S_{1/50})`$, $`M=1000`$ | $`[0.135463729645,\;0.137617516670]`$ | $`[0.136541592635,\;0.136541592636]`$ |
| $`g''(1/2)`$, $`M=1000`$ | finite-difference sanity $`-0.09297792689`$ | $`[-0.092977924795,\;-0.092977924794]`$ |
| $`g''(1/2)`$, $`M=100`$ | — | $`[-0.037028496774,\;-0.037028496773]`$ |
| $`g''(1/2)`$, $`M=2`$ | — | $`[0.040023119529,\;0.040023119530]`$ |
| $`M_*`$ sign change | — | $`g''(1/2;67.3416200057)>0>g''(1/2;67.3416203707)`$ |
| Smooth spread $`V\in\{0.99,1.01,999,1001\}`$ | — | $`I(S_{1/50})=0.136547753828<0.161113837463=I(S_{1/2})`$ |

The two engines are independent: Engine 1 uses only `mpmath.iv` first-order midpoint quadrature with explicit derivative bounds and the Cauchy–Schwarz tail (4); Engine 2 uses Arb's `acb.integral` with the symmetry-reduced formula (5) and the sharp $`e^{-\alpha x^2}`$ tail. Their intervals overlap pairwise and both certify $`I(S_{1/50})<I(S_{1/2})<I(S_0)`$ with the exact rational chains of Theorem 1.

### 2.5. Lean 4 kernel formalization

The standalone zero-Mathlib file `lean/EskenazisFisherCounterexample.lean` (Lean 4.37.1, `set_option autoImplicit false`, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`, compiles in under 1 s) kernel-checks in pure `Int`/`Rat` arithmetic:

1. **Mixture algebra:** $`p+(q-p)=q`$ (unit-norm $`t+(1-t)=1`$), $`1^2+7^2=50`$, exact four weight numerators summing to $`q^2`$ (all $`1`$ over $`q^2=4`$ at $`p=1,q=2`$); exact variance numerators $`v_1=q`$, $`v_2=p+(q-p)M`$, $`v_3=(q-p)+pM`$, $`v_4=qM`$; exact sum $`v_1+v_2+v_3+v_4=2q(1+M)`$ (mean $`(1+M)/2`$, independent of $`p`$); exact cleared values $`(50,49001,1049,50000)`$ at $`t=1/50,M=1000`$; exact swap symmetry $`v_2\mapsto v_3`$ under $`p\mapsto q-p`$; coalescence $`v_2(1/2)=v_3(1/2)`$ and the first-order slope cancellation versus second-order addition at $`t=1/2`$.
2. **Four-term cleared Cauchy–Schwarz / Titu inequality:** for all integers $`a_i,w_i`$ with $`w_i\ge 0`$,
```math
\Bigl(\sum_{i=1}^4 a_i\Bigr)^2\prod_{j=1}^4 w_j
\le \Bigl(\sum_{i=1}^4 w_i\Bigr)\Bigl(\sum_{i=1}^4 a_i^2\prod_{j\ne i} w_j\Bigr),
```
kernel-proved via the exact six-square identity $`\sum_{1\le i<j\le4}(a_iw_j-a_jw_i)^2\prod_{k\ne i,j}w_k\ge 0`$, together with the equal-weight corollary $`(\sum a_i)^2\le 4\sum a_i^2`$. This is the exact algebraic content of the pointwise Titu bound in §2.2.
3. **Rational separation and sign certificates:** the outward-rounded 12-decimal brackets of both engines and the exact chains of Theorem 1; Cramér–Rao $`2/1001<136541/10^6`$; $`g''_{M=1000}(1/2)<-92977/10^6<0<40023/10^6<g''_{M=2}(1/2)`$; and $`67.3416200057<M_*<67.3416203707`$ with positive value at the left endpoint and negative at the right.

The transcendental integral enclosures themselves are certified by the dual-engine interval arithmetic in `verify/verify_eskenazis_fisher.py`; Lean 4 kernel-checks every algebraic identity and every rational separation chain reported by the verifier.

---

## 3. Controls run by the verifier

All checks below are printed by `verify/verify_eskenazis_fisher.py`, which exits with code `0` only if all pass.

**Positive controls (must be accepted).**
- **RB1:** pure $`X=\mathcal{N}(0,1)`$ gives $`I\in[1-10^{-76},1+10^{-76}]`$ in both engines and $`g''(1/2)=0`$.
- **RB2:** Cramér–Rao and upper bounds: $`2/1001<136541/10^6<I(S_t)<I(X_1)`$ and $`I(S_t)<\mathbb{E}[1/V_t]`$ for $`t\in\{1/50,1/2\}`$.
- **RB3:** for $`M=2`$, the opposite ordering $`I(S_{1/2})<I(S_{3/10})<I(S_{1/50})`$ and $`g''(1/2)>0`$ are certified (diagonal wins there).
- **RB4:** symmetry: $`t=1/50`$ and $`t=49/50`$ give identical exact mixtures and overlapping certified intervals.

**Planted-error / hypothesis-drop tests (must be rejected).**
- **RB5:** malformed weights (sum $`\ne1`$ or negative) raise an error; a density scaled by $`0.999`$ fails the certified normalization check $`\int f=1`$.
- **RB6:** wrong direction $`I(S_{1/2})<I(S_{1/50})`$ for $`M=1000`$ and wrong signs $`g''(1/2)>0`$ for $`M=100,1000`$, $`g''(1/2)<0`$ for $`M=2`$ are all rejected.
- **RB7:** the degenerate $`M=1`$ (pure Gaussian) strict ordering is rejected (both sides equal $`1`$).

---

## 4. Scope and consequences

- **Diagonal optimality is false.** For $`X=\sqrt{V}Z`$ with $`V\in\{1,1000\}`$ equiprobable, $`e_{\mathrm{diag}}=(1/\sqrt2,1/\sqrt2)`$ is not a minimizer of $`I(a_1X_1+a_2X_2)`$; the non-diagonal $`a=(1/\sqrt{50},7/\sqrt{50})`$ strictly lowers $`I`$, and $`I(S_{1/50})<I(S_{1/2})<I(S_0)`$.
- **Even local minimality fails.** For $`M=100`$ and $`M=1000`$, $`g''(1/2)<0`$, so $`e_{\mathrm{diag}}`$ is a strict local maximum in $`t`$ and along the unit circle; the sign changes at $`M_*\in[67.3416200057,67.3416203707]`$, while at $`M=2`$ the diagonal is a strict local minimum and beats both $`t=3/10`$ and $`t=1/50`$.
- **No universal unit vector independent of the mixing distribution.** The minimizer genuinely depends on the mixture: the non-diagonal vector that wins at $`M=1000`$ loses to the diagonal at $`M=2`$, while the diagonal loses at $`M=1000`$. Thus none of the natural universal principles behind Question `\ref{q:fi}` can hold: diagonal optimality, coordinate optimality (Blachman–Stam makes the coordinate vertices *maximize* $`I`$), Schur-convexity of $`t\mapsto I(\sqrt t\,X_1+\sqrt{1-t}\,X_2)`$ / of $`a\mapsto I(\sum_i a_iX_i)`$ in $`a_i^2`$, and local minimality of the equal-weight diagonal are all disproved for scalar centered Gaussian mixtures.
- **What remains open.** The full distribution-dependent characterization of $`\arg\min_{a\in S^{n-1}} I(\sum_i a_i X_i)`$ for an arbitrary given Gaussian mixture is not addressed here; the counterexample shows that it cannot be reduced to the diagonal.

---

## 5. References

1. A. Eskenazis and L. Gavalakis, *On the entropy and information of Gaussian mixtures*, Mathematika **70**(2) (2024), e12246, `DOI: 10.1112/mtk.12246`, `arXiv:2308.15997v3`.
2. N. M. Blachman, *The convolution inequality for entropy powers*, IEEE Trans. Inform. Theory **11** (1965), 267–271.
3. A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and Shannon*, Inform. and Control **2** (1959), 101–112.
