# Counterexample to Universal Diagonal Optimality of Fisher Information for Centered Gaussian Mixtures

**Status:** Certified disproof (dual-engine 256-bit interval arithmetic + standalone Lean 4.37.1 kernel check)  
**Sole human author:** Pranav Bijwe (MIT License)  
**Target problem:** Alexandros Eskenazis and Lampros Gavalakis, *On the entropy and information of Gaussian mixtures*, *Mathematika* **70**(2) (2024), e12246, `DOI: 10.1112/mtk.12246`, `arXiv:2308.15997v3`, Section 1.1, Question `\label{q:fi}`.

> *Let $`X_1,\ldots,X_n`$ be i.i.d. Gaussian mixtures. For which unit vectors $`(a_1,\ldots,a_n)`$ in $`\mathbb{R}^n`$ is the Fisher information of $`\sum_{i=1}^n a_i X_i`$ minimised?*

## Main Result

For scalar centered Gaussian mixtures, the universal diagonal principle behind Question `\ref{q:fi}` is **false**. Let
```math
Z\sim\mathcal{N}(0,1),\qquad V\in\{1,1000\}\ \text{equiprobable},\quad V\perp Z,\qquad X=\sqrt{V}\,Z,
```
and let $`X_1,X_2`$ be i.i.d. copies of $`X`$. Put $`S_t=\sqrt{t}\,X_1+\sqrt{1-t}\,X_2`$, a four-component centered Gaussian mixture with equal weights $`1/4`$ and variances $`1,\;t+(1-t)M,\;(1-t)+tM,\;M`$. Then, rigorously certified at 256 bits in two independent engines:

```math
I(S_{1/50}) \in [0.1365415926353081607,\;0.1365415926353081611],
\quad
I(S_{1/2}) \in [0.1611104637610932685,\;0.1611104637610932690],
```
```math
I(S_0)=I(X_1) \in [0.415952548639925169,\;0.415952548639925170].
```
Hence $`I(S_{1/50})<I(S_{1/2})<I(S_0)`$, i.e. the non-diagonal unit vector $`a=(1/\sqrt{50},\,7/\sqrt{50})`$ strictly beats the equal-weight diagonal $`e_{\mathrm{diag}}=(1/\sqrt2,1/\sqrt2)`$:
```math
I\!\left(\frac{X_1}{\sqrt{50}}+\frac{7X_2}{\sqrt{50}}\right)
\;\approx\;0.136542
\;<\;
0.161110
\;\approx\;
I\!\left(\frac{X_1+X_2}{\sqrt2}\right).
```

Moreover $`g(t):=I(S_t)`$ satisfies $`g(t)=g(1-t)`$ and $`g''(1/2)=-0.092977924794837779\ldots<0`$ at $`M=1000`$, so $`e_{\mathrm{diag}}`$ is a **strict local maximum**, not even a local minimum. The full picture is a sign-changing dichotomy controlled by a certified critical threshold:

| Parameter $`M`$ | Certified $`g''(1/2)`$ | Fisher-information ordering / behavior |
| :--- | :--- | :--- |
| $`M=1`$ | $`0`$ | pure Gaussian: $`I(S_t)=1`$ for all $`t`$ (degenerate control) |
| $`M=2`$ | $`+0.0400231195292819166\ldots > 0`$ | diagonal wins: $`I(S_{1/2})=0.669324537893\ldots < I(S_{3/10})=0.670181779530\ldots < I(S_{1/50})=0.675774245572\ldots`$ |
| $`M=100`$ | $`-0.0370284967737281265\ldots < 0`$ | diagonal loses: $`I(S_{3/10})=0.120024969802862057\ldots < I(S_{1/2})=0.120605956314875070\ldots`$ |
| $`M=1000`$ | $`-0.0929779247948377791\ldots < 0`$ | diagonal loses: $`I(S_{1/50})=0.136541592635308161\ldots < I(S_{1/2})=0.161110463761093269\ldots < I(S_0)=0.415952548639925169\ldots`$ |
| $`M_*`$ | $`0`$ | certified sign-change threshold $`M_*\in[\,67.3416200057,\;67.3416203707\,]`$ |

**Consequences.**
- **No universal unit vector** $`a\in S^{n-1}`$ (independent of the mixing distribution) minimizes $`I(\sum_i a_i X_i)`$ for all centered scalar Gaussian mixtures: the winner at $`M=1000`$ is beaten by the diagonal at $`M=2`$, and the diagonal is beaten at $`M=1000`$.
- Refutes **diagonal optimality**, **coordinate optimality** (Blachman–Stam makes the vertices maximize $`I`$), **Schur-convexity** of Fisher information in the squared coefficients, and even **local minimality** of the equal-weight diagonal.
- Smooth positive perturbations of $`V\in\{1,1000\}`$ inherit the strict inequality (continuity by dominated convergence, with an explicit uniform envelope; numerically checked for $`V\in\{0.99,1.01,999,1001\}`$).
- The distribution-dependent characterization of $`\arg\min_a I(\sum_i a_iX_i)`$ for a given mixture remains open.

The complete proof, including both tail bounds, the uniform dominated-convergence justification of $`g''(1/2)`$, the sharp symmetry-reduced formula, the critical threshold, and all controls, is in [`PROOF.md`](PROOF.md).

---

## Verification Summary

`bash verify/replay.sh` runs the dual-engine verifier and the Lean 4 type-check/audit. The verifier exits $`0`$ only if all claims and all 7 Red-Beam controls pass; it runs in about $`1.4`$ seconds.

### Two independent 256-bit engines

| Quantity ($`M=1000`$ unless stated) | Engine 1 (`mpmath.iv` midpoint + Cauchy–Schwarz tail) | Engine 2 (`flint.arb` integral + Cauchy–Schwarz tail) |
| :--- | :--- | :--- |
| $`I(S_0)`$ | $`[0.412804788386,\;0.419100210884]`$ | $`[0.415952548639,\;0.415952548640]`$ |
| $`I(S_{1/2})`$ | $`[0.159805267476,\;0.162415383986]`$ | $`[0.161110463761,\;0.161110463762]`$ |
| $`I(S_{1/50})`$ | $`[0.135463729645,\;0.137617516670]`$ | $`[0.136541592635,\;0.136541592636]`$ |
| $`g''(1/2)`$, $`M=1000`$ | finite-difference sanity $`\approx -0.09297792689`$ | $`[-0.092977924795,\;-0.092977924794]`$ |
| $`g''(1/2)`$, $`M=100`$ | — | $`[-0.037028496774,\;-0.037028496773]`$ |
| $`g''(1/2)`$, $`M=2`$ | — | $`[0.040023119529,\;0.040023119530]`$ |
| $`M_*`$ | — | $`g''(1/2;67.3416200057)>0>g''(1/2;67.3416203707)`$ |

Engine 1 uses only `mpmath.iv` first-order midpoint interval quadrature with an explicit derivative bound, plus the 1-line Cauchy–Schwarz tail bound; Engine 2 uses `acb.integral` with the symmetry-reduced formula $`\partial_t^2q(x,1/2)=x^2(2g\,g_{tt}\,f-g^2f_{tt})/f^2`$ and a sharp $`e^{-\alpha x^2}`$ tail with $`\alpha=\tfrac12(U^{-1}-M^{-1})`$, $`U=(1+M)/2`$.

Exact rational separation chains certified by both engines (mirrored in Lean):
```math
\text{Engine 1:}\quad I(S_{1/50}) \le \frac{138852}{10^6} < \frac{158250}{10^6} \le I(S_{1/2}) \le \frac{163971}{10^6} < \frac{408791}{10^6} \le I(S_0),
```
```math
\text{Engine 2:}\quad I(S_{1/50}) \le \frac{136542}{10^6} < \frac{161110}{10^6} \le I(S_{1/2}) \le \frac{161111}{10^6} < \frac{415952}{10^6} \le I(S_0),
```
```math
\text{Cramér–Rao:}\quad \frac{2}{1001} < \frac{136541}{10^6},
\qquad
g''_{M=1000}(1/2) < -\frac{92977}{10^6} < 0 < \frac{40023}{10^6} < g''_{M=2}(1/2).
```

### Red-Beam controls (7/7 PASS)

- **RB1:** $`M=1`$ pure standard Gaussian control: $`I(S_t)=1`$ in both engines and $`g''(1/2)=0`$.
- **RB2:** Cramér–Rao and upper bounds: $`2/1001<136541/10^6<I(S_t)<I(X_1)`$ and $`I(S_t)<\mathbb{E}[1/V_t]`$.
- **RB3:** $`M=2`$ positive control where the diagonal strictly wins and $`g''(1/2)>0`$.
- **RB4:** exact symmetry $`t=1/50`$ versus $`t=49/50`$ (identical mixtures, overlapping intervals).
- **RB5:** planted density-normalization corruption (weights not summing to $`1`$, negative weight, $`0.999`$-scaled density) rejected.
- **RB6:** planted wrong-direction and wrong-sign claims rejected ($`I(S_{1/2})<I(S_{1/50})`$; $`g''(1/2)>0`$ at $`M=100,1000`$; $`g''(1/2)<0`$ at $`M=2`$).
- **RB7:** degenerate $`M=1`$ strict ordering $`I(S_{1/50})<I(S_{1/2})`$ rejected (both equal $`1`$).

### Scope of Lean 4 Formalization

`lean/EskenazisFisherCounterexample.lean` is a standalone zero-Mathlib Lean 4.37.1 file (`set_option autoImplicit false`, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`; 23 public theorems, compiles in under 1 second).

- **Formally kernel-checked in Lean 4 (`lean/EskenazisFisherCounterexample.lean`, zero Mathlib, 23 theorems):**
  1. Exact 4-component mixture variance and weight algebra over `Int`: `v1Num..v4Num`, `variance_sum_general`, `mean_variance_cleared`, `cleared_variances_t_1_50_M_1000`, `unit_norm_t_plus_one_minus_t`, `unit_norm_sqrt50`, `w11`/`w22`/`w12`, `weights_sum_general`, `weights_half_all_quarter`, `variance_symmetry_swap` ($`t \leftrightarrow 1-t`$), `midpoint_variances_equal`, `mixed_slopes_sum_zero`, `midpoint_first_order_cancellation`, `midpoint_second_order_adds`, and `moving_weights_second_order`.
  2. The exact 4-term cleared Cauchy–Schwarz / Titu inequality (`titu4_six_squares`, `titu4_inequality`, `titu4_equal_weights`) for all integers $`a_i`$ and nonnegative integer denominators $`w_i`$:
     ```math
     \Bigl(\sum_{i=1}^4 a_i\Bigr)^2\prod_{j=1}^4 w_j \le \Bigl(\sum_{i=1}^4 w_i\Bigr)\Bigl(\sum_{i=1}^4 a_i^2\prod_{j\ne i} w_j\Bigr).
     ```
  3. Exact `Rat` inequalities checking the separation and sign orderings of the hardcoded outward-rounded rational interval endpoints reported by the two numerical engines (`engine1_interval_separation`, `engine2_interval_separation`, `cramer_rao_bracket`, `gpp_sign_opposition`, `mstar_bracket`, `mstar_endpoint_signs`).
- **Proved in prose / verified computationally outside Lean 4:** Gaussian densities, probability measures, Fisher information integrals $`I(S_t)`$, and derivatives $`g''(1/2)`$ are **not** defined inside Lean 4. The transcendental integral enclosures for $`I(S_0)`$, $`I(S_{1/2})`$, $`I(S_{1/50})`$, $`g''(1/2)`$ at $`M \in \{1, 2, 100, 1000\}`$, the critical threshold bracket $`M_* \in [67.3416200057, 67.3416203707]`$, the smooth-perturbation check, and all 7 Red-Beam controls are certified outside Lean 4 by the two independent 256-bit interval-arithmetic engines (`mpmath.iv` and `flint.arb`) in `verify/verify_eskenazis_fisher.py`. The analytic tail bounds, uniform dominated-convergence justification for differentiating under the integral sign, the symmetry-reduced formula for $`g''(1/2)`$, and perturbation continuity are proved in prose in `PROOF.md`.

---

## Repository Contents

| File | Description |
| :--- | :--- |
| [`PROOF.md`](PROOF.md) | Complete self-contained proof: explicit counterexample, strict local maximum and $`M_*`$ threshold, elementary and Cauchy–Schwarz tail bounds, uniform DCT justification for $`g''(1/2)`$, sharp symmetry-reduced formula, dual-engine table, Lean summary, controls, and scope. |
| [`verify/verify_eskenazis_fisher.py`](verify/verify_eskenazis_fisher.py) | Standalone dual-engine verifier (`mpmath.iv` + `flint.arb`, 256-bit; exact 10^-6 rational chains, outward-rounded 12/21-decimal brackets matched to Lean, $`M_*\in[67.3416200057,67.3416203707]`$, smooth-perturbation check, 7/7 Red-Beam controls; runs in about 1.4 s). |
| [`lean/EskenazisFisherCounterexample.lean`](lean/EskenazisFisherCounterexample.lean) | Standalone zero-Mathlib Lean 4.37.1 algebraic and rational-separation core (mixture variance/weight algebra, $`t\leftrightarrow1-t`$ symmetry, 4-term Titu/Cauchy–Schwarz six-square identity, rational interval-endpoint separation checks). |
| [`verify/audit_lean.py`](verify/audit_lean.py) | Mechanical Lean auditor (forbidden-token scan, `autoImplicit false`, exhaustive `#print axioms`, anti-vacuity structure check). |
| [`verify/replay.sh`](verify/replay.sh) | One-command replay: dual-engine Python verifier, Lean type-check, and strict Lean audit. |
| [`verify/verify.log`](verify/verify.log) | Captured output of the verifier (all checks pass). |
| [`DECISION_CARD.md`](DECISION_CARD.md) | Primary-source convention record for Question `\ref{q:fi}`. |

### Quick Replay

```bash
bash verify/replay.sh
```

Standalone Lean check and strict audit:

```bash
lean lean/EskenazisFisherCounterexample.lean
python3 verify/audit_lean.py lean/EskenazisFisherCounterexample.lean --strict-warnings --require-autoimplicit-false
```

---

## Author and AI Assistance Disclosure

- **Sole human author:** Pranav Bijwe (MIT License).
- **AI assistance:** This work was developed using AI research and verification agents. **Gemini 4 Neon** contributed orchestration, the extreme two-point scale-mixture attack strategy, the isolated 5-Gate Blind Skeptical Referee verification, the independent dual-engine `mpmath.iv`/`flint.arb` cross-check, and the certification of the sign-change threshold $`M_*\in[67.3416200057,67.3416203707]`$. **DeepSeek** contributed the counterexample discovery, 256-bit Arb certification of $`I(S_{1/50})<I(S_{1/2})<I(S_0)`$ and $`g''(1/2)<0`$, the standalone Lean 4 formalization, and the release packaging. All claims are backed by the machine-checked artifacts in this repository.

## License

MIT License — see [`LICENSE`](LICENSE).
