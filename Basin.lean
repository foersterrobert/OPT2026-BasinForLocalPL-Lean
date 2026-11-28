import Basin.Examples
import Basin.FromReach

/-!
# An explicit basin for local PL — the machine-checked proof

A standalone Lean 4 development.  It imports Mathlib and nothing else, and it
proves exactly one thing.

## The theorem

`Basin.basin_theorem` is Theorem 1 of the paper, in the paper's own symbols.  Its
hypotheses are

* **(A1)** `hreach : HasReachAtLeast S τ₀` — Federer's reach, in its definitional
  form;
* **(A2)** `hPL` — the Polyak–Łojasiewicz inequality
  `2μ(f(x) - f⋆) ≤ ‖∇f(x)‖²` on the tube `U`, in its *first-order* form only;
* **(A3)** `hf_diff`, `hf_lip` — `∇f` is `L`-Lipschitz on `U`;
* **(A4)** `hHess`, `hHlip` — `∇²f` is `L_H`-Lipschitz on `U`;

together with the setting `S = argmin f`, `f⋆ = inf f`, `U = S^{d₀}`, the paper's
tuning `η = 1/L`, `a = 1/√(2κ)`, `ρ = (1-a)/(1+a)`, `v₀ = 0`, and the
radius (3)

`dist(x₀,S) ≤ r⋆ = (1/√κ)·min{d₀/42, μ/(84 L_H), τ₀/14500}`;

and its conclusion is

`x_n ∈ U`,  `x'_n ∈ U`,  `f(x_n) - f⋆ ≤ 2·exp(-n/(3√κ))·(f(x₀) - f⋆)`.

(A3) and (A4) appear in the pointwise form the definition of `C²` unfolds to —
`f` differentiable on `U`, `∇f` differentiable at each point of `U` with
derivative field `H`, and `H` Lipschitz on `U` — which on the *open* set `U` is
exactly "`f` is `C²` on `U`, with those two Lipschitz bounds".

`S ≠ ∅` is carried by Lean's encoding of the reach — a nearest point is asserted
to *exist* in `S` — and boundedness of `f` below then follows.  The paper states
`S ≠ ∅` explicitly in its setting, as it should: other conventions assign
infinite reach to the empty set.

The three entries are the three obstructions.  The working width is `ω = 84 R`
with `R = √κ r⋆` — no separate width is needed — and the first two entries are
what `ω` has to fit: the iterates travel `2Kₑ R` from `S` and the descent bound
needs four times that inside the tube, hence `84 ≥ 8Kₑ`; `ω/2 ≤ d₀` prints
`d₀/42`, and `L_H ω ≤ μ` prints `μ/(84 L_H)`.  The
third is the contraction budget `2√2 C_E R ≤ τ₀` at the geometric scale `τ₀`
itself — (R2) holds with the constant exactly `1`, so no cushion is needed —
and `2√2·5085 ≤ 14383 ≤ 14500`.

`Basin.basin_theorem_tube` is the same statement on a single working tube.  The
geometric scale `τ` and the working width `ω` are separate parameters of
`Basin.ReachFrame`, which is what keeps the budget constant `14500` out of the
domain entry — and what lets the curvature scale `μ/L_H` be charged by the
*domain* only, never by the geometry.

## Nothing is taken as stated

The theorem has **no** hypothesis beyond (A1)–(A4), the setting, the tuning and
the radius.  The paper takes four facts from the literature — (P1)–(P2)
(the local Morse–Bott property, Rebjock–Boumal Cor. 2.17) and the three
positive-reach estimates (R1), (R2), (R3) — and all four are *proved* here.

**(P1)–(P2).**  `Basin/MorseBott/` is a from-scratch formalization of
Rebjock–Boumal's Corollary 2.17, `Basin.MorseBott.muPL_implies_muMB`: for a `C²`
function, `μ`-PL at a local minimizer implies the `μ`-Morse–Bott property, with
the same modulus.  `Basin/MorseBottBridge.lean` instantiates it at `p ∈ S`: at a
*global* minimizer the equal-value local minimizers are exactly `S`
(`Basin.localMinSet_eq_argminSet`), the Riesz identification turns the
derivative field `H` into the second Fréchet derivative
(`Basin.morseBott_hessian_apply`), and Federer's tangent cone of the resulting
`C¹` graph is its tangent space
(`Basin.federerTangentConeAt_iff_mem_of_localSubmanifold`).  The two exports are
`Basin.tangent_exists_of_pl` (P1) and `Basin.normalhess_of_pl`
(P2).  Because `T_pS = ker ∇²f(p)` is the kernel of the Hessian
*operator*, no symmetry of `∇²f` is needed for either.

In particular all three classical positive-reach estimates are proved here:

* **(R1)** the proximal-normal inequality `‖P_p^⊥(q-p)‖ ≤ ‖q-p‖²/(2τ)`
  (`Basin.norm_chord_sub_tang_le`), from `HasReachAtLeast`;
* **(R2)** the frame-rotation estimate `‖P_p - P_q‖ ≤ ‖p-q‖/τ₀`, which the paper
  quotes from the literature, is here *derived* from (A1)–(A4) with the constant
  exactly `1` (`Basin.norm_tang_sub_le_sharp`).  See below;
* **(R3)** the projection Lipschitz estimate on a reach tube
  (`Federer.federer_projection_lipschitz_on_closed_sublevel_from_proximal_normal`),
  from Federer's 4.8(7), as in his proof of 4.8(8).

### How (R2) is proved

`Basin.tang_var_of_pl` — the Davis–Kahan bound `‖P_p - P_q‖ ≤ (L_H/μ)‖p-q‖`,
from (P2) and (A4) — is *not* (R2): its constant is `L_H/μ`, and
charging the budget at that scale would print `μ/(14500 L_H)`.  It enters only
as the crude input that makes a chart of `S` over `T_pS` exist.  The chart gives
a *local* estimate, and the sharp global constant comes from feeding
Boissonnat–Lieutier–Wintraecken's metric characterization of the reach into
Lieutier–Wintraecken's tangent-variation bound, both proved here from the ground
up, in the order the paper prints them:

1. `Basin.chartMap_surjOn` — Brouwer's fixed-point theorem applied to
   `z ↦ z - P_p(π(p+z) - p) + w`, a self-map of a tangent ball because a tangent
   ray leaves `S` only quadratically (`Basin.infDist_ray_le`, a Dini
   comparison).  Brouwer is not in Mathlib: `Basin/Brouwer/` vendors the
   MIT-licensed cubical-Sperner proof of `harfe/fixed-point-theorems-lean4`.
   `Basin.chart_injective` is (R1) against the crude bound.
2. `Basin.chart_taylorBound` — (R1) read in the chart is a *uniform* second-order
   Taylor bound; at the parameters `basin_theorem_tube` supplies its constant is
   `(500/499)(62500/62499)/(2τ₀) ≤ 1.0021/(2τ₀)`.
3. `Basin.TaylorBound.lipschitz_sharp` — a uniform Taylor bound with constant `c`
   makes the derivative field `2c`-Lipschitz, **exactly**: Rademacher supplies a
   second derivative a.e., the Taylor bound bounds its diagonal, Clairaut
   (`second_derivative_symmetric_of_eventually_of_real`) makes it symmetric, and
   polarization (`Basin.opNorm_le_of_diag`) — an identity, hence lossless — turns
   the diagonal bound into an operator bound.  The crude finite-difference route,
   also proved here (`Basin.SecondForm`), gives only `6c`; the loss would show up
   in the radius.
4. `Basin.ae_line_notMem` — Fubini, because Rademacher's "almost every" is almost
   every point *of the space* while a mean-value argument runs along a segment,
   which is null; together with `Basin.norm_sub_le_of_ae_deriv_le`, the
   one-dimensional mean-value inequality under an a.e. derivative bound, which
   Mathlib does not have.
5. `Basin.angLe_of_seq` — the chaining principle, in the *angle* metric of
   `Basin.AngleGap` rather than the operator norm, with the chart's loss sent to
   zero before chaining.  Chains come from partitioning a curve
   (`Basin.angLe_of_path`), so the estimate reads against the intrinsic distance
   `Basin.Federer.intrinsicEDist`: that is Lieutier–Wintraecken's Theorem 4,
   `Basin.angLe_intrinsic`.
6. `Basin.Federer.intrinsicEDist_le_arcOf` — Boissonnat–Lieutier–Wintraecken's
   Lemma 3, `d_S(p,q) ≤ 2τ₀ arcsin(‖p-q‖/(2τ₀))`, which supplies the curve.
   Dyadic midpoint refinement never lengthens the total arc
   (`Basin.Federer.sum_arcOf_dyadicSeq_le`) and contracts
   (`Basin.Federer.dyadicSeq_norm_le_pow`), so the levels, read as step functions
   `t ↦ D_k(⌊t·2^k⌋)` on `[0,1]`, converge uniformly; the limit
   `Basin.Federer.dyadicLimit` is a continuous path inside `S` from `p` to `q`
   no longer than the arc — `S` is closed, and `(3/4)^k` is an explicit modulus
   of continuity at scale `2^-k`.

Feeding 6 into 5 gives `∠(T_p,T_q) ≤ 2 arcsin(‖p-q‖/(2τ₀))`
(`Basin.angLe_le_two_arcsin`), and the double-angle identity
`sin(2 arcsin u) = 2u√(1-u²) ≤ 2u` turns that into (R2) with the constant `1`.

## What is derived rather than assumed

* **quadratic growth, strong aiming** (7) — `Basin.growth_of_hess`,
  `Basin.aiming_of_hess`; **the chord bound** (6) —
  `Basin.chord_lower_of_hess`, which rests on `∇²f(p) ⪰ 0` at a minimizer
  (`Basin.hess_psd_at_argmin`, proved rather than quoted); **the Lyapunov entry
  condition** — `Basin.lyap_zero_le_of_dist`.
* **the geometry** — (R1) and (R3) from `HasReachAtLeast`, the curvature error
  (`Basin.ReachFrame.norm_curvErr_le_lip`), the frame perturbation
  (`Basin.lyapB_frame_change`), the frozen step, the tube invariant, the
  induction, and the numeric constant bounds `K_e ≤ 10.4`, `K_e' ≤ 39.60`,
  `C_E ≤ 5085` over all `κ ≥ 1`.
-/
