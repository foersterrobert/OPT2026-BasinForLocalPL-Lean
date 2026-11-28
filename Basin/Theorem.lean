import Basin.PaperTheorem
import Basin.NormalExpansion
import Basin.HessPSD
import Basin.MorseBottBridge
import Basin.Entry
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Theorem 1 with growth and aiming *derived*, not assumed

`Basin.basin_paper_radius` takes quadratic growth (`hQG`) and strong aiming
(`haim`) as hypotheses on the whole tube.  In the paper they are not hypotheses:
Lemma 3 derives both from (P2) — which is (A2)
through (P1)–(P2) — and (A4), on the region `{L_H·dist(·,S) ≤ μ/2}`, and that is
exactly what the curvature entry `μ/(84 L_H)` of the radius (3) buys.

This file closes that gap.  `basin_theorem_frame` below takes

* **(A1)** the reach data, as `G : ReachFrame S τ ω`;
* **(A2)** only through `hPL`, the Polyak–Łojasiewicz inequality
  `2μ(f - f⋆) ≤ ‖∇f‖²` on `U`.  The normal Hessian bound (P2)
  (`⟪∇²f(p)u,u⟫ ≥ μ‖u‖²` for `u ⟂ T_pS`, cited in the paper to Rebjock–Boumal)
  is *derived* from it inside the proof by `Basin.normalhess_of_pl`;
* **(A3)** `hf_diff`, `hf_lip` — `∇f` is `L`-Lipschitz on `U = halfTube S ω`;
* **(A4)** `hHlip` — `∇²f` is `L_H`-Lipschitz on `U`;
* the parameter tuning, and the radius,

and *derives everything else* internally, so that not one of `hnormalhess`,
`hQG`, `haim`, `hhess` or the Lyapunov entry condition appears in the
statement:

* `hnormalhess`, the normal Hessian bound (P2) —
  `Basin.normalhess_of_pl` of `Basin/MorseBottBridge.lean`, i.e.
  (P2): the local Morse–Bott property of Rebjock–Boumal, proved from
  (A2)–(A4) in `Basin/MorseBott/`, says that `∇²f(p)` is `μ`-coercive on the
  orthogonal complement of its kernel, and that that kernel is `T_pS`.

* `hQG`, `haim` — at `y ∈ U` write `y = p + u` with `p = π(y)`, `u = e(y)`,
  `u ⟂ T_pS` (`ReachFrame.tang_normal`); the curvature entry gives
  `L_H‖u‖ ≤ μ/2`; `Basin.growth_on_halfTube` and `Basin.aiming_on_halfTube` —
  the tube-level forms of Lemma 3 already proved in `NormalExpansion.lean` —
  then apply, once the second directional derivative
  `Q_y(s) = ⟪∇²f(p+su)u,u⟫` (`Basin.hessQ`) and its four required properties
  are supplied from the Hessian field `H`.
* `hhess`, the chord bound (6) — `Basin.chord_lower_of_hess` of
  `Basin/HessPSD.lean`, at `ε = μ/2`, from the same `H` and (A4) together with
  positive semidefiniteness of `∇²f` at a minimizer.  The tuning inequality
  `εη ≤ a` it has to satisfy is `(μ/2)η ≤ a'/√2`, which follows from
  `a' = √(μη) ≤ 1`.
* the Lyapunov entry condition `Λ₀ ≤ L_c r²` — `Basin.lyap_zero_le_of_dist`
  of `Basin/Entry.lean`, from the paper's own *distance* condition
  `dist(x₀,S) ≤ r`, which is what the two headline theorems now take.

## The growth constant is `5μ/12`, and that is what the assembly assumes

Lemma 3 (growth bound) delivers `f(x)-f⋆ ≥ (5μ/12)‖u‖²`, and that is exactly the constant
the assembly is built on: the coercivity chain converts the Lyapunov value into
a distance through `Basin.cg = √(12/5)`, and

  `f - f⋆ ≥ (5μ/12)d²  ⟺  d ≤ √(12/5)·√((f-f⋆)/μ) = c_g·√((f-f⋆)/μ)`.

So `hQG` is stated with `5μ/12` throughout (`Coercivity`, `TubeStrong`, `Main`,
`PaperTheorem`), there is no rescaling of `μ`, and `a' = √(μ/L) = κ^{-1/2}` is
the paper's own tuning.  Strong aiming is taken at the paper's `μ̄ = μ/2`, which
Lemma 3 (aiming bound) supplies since `μ̄ ≤ 2μ/3`.

## One bookkeeping point

**The curvature entry is consumed at the scale of the working tube,
`hcurv : L_H ω ≤ μ`.**  `hQG`, `haim` and the one-sided Hessian bound are
quantified over all of `halfTube S ω` throughout the assembly (`Coercivity`,
`TubeStrong`, `Main`), so the region `{L_H·dist(·,S) ≤ μ/2}` must contain the
whole working tube, i.e. `L_H·(ω/2) ≤ μ/2`.  This is exactly the paper's
(7), and it is why the geometric scale `τ` and the working width `ω` are
*independent* parameters of `ReachFrame`: the reach entry `14500 r ≤ a'τ` is
charged to `τ`, the curvature and domain entries `84 r ≤ a'ω` and `L_H ω ≤ μ`
to `ω`.
-/

noncomputable section

open Set
open scoped NNReal

namespace Basin

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

/-! ## The normal segment stays in the tube -/

/-- The segment `[π(y), y]` lies in the tube: every point of it is at distance
at most `dist(y,S)` from `S`.  This is the domain entry of the radius, in the
form the development uses it (`U = halfTube S ω`). -/
theorem normal_segment_mem_halfTube (G : ReachFrame S τ ω) {y : E d}
    (hy : y ∈ halfTube S ω) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    G.proj y + s • G.nres y ∈ halfTube S ω := by
  have hpS : G.proj y ∈ S := G.proj_mem y hy
  have hnu : ‖G.nres y‖ = Metric.infDist y S := G.norm_nres_eq y hy
  have h1 : Metric.infDist (G.proj y + s • G.nres y) S
      ≤ dist (G.proj y + s • G.nres y) (G.proj y) :=
    Metric.infDist_le_dist_of_mem hpS
  have h2 : dist (G.proj y + s • G.nres y) (G.proj y) = s * ‖G.nres y‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs0]
  have h3 : s * ‖G.nres y‖ ≤ ‖G.nres y‖ := by
    nlinarith [norm_nonneg (G.nres y)]
  have hylt : Metric.infDist y S < ω / 2 := hy
  simp only [halfTube, openMetricTube, Set.mem_ofPred_eq]
  rw [hnu] at h2 h3
  linarith

/-! ## Lemma 3 on the tube, from a Hessian field

`Basin.growth_on_halfTube` and `Basin.aiming_on_halfTube` already put Lemma 3
in the `∀ y ∈ halfTube S ω, …` shape that `hQG` and `haim` have.  What they take
as input is the *second directional derivative* `Q y s = ⟪∇²f(p+su)u,u⟫` together
with four facts about it.  This section supplies all four from a Hessian field
`H` — i.e. from (A2) through (P2), and (A4) — so that nothing about
growth or aiming has to be assumed. -/

section Derive

variable {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {mu LH : ℝ}

/-- `Q_y(s) = ⟪∇²f(π(y)+s e(y)) e(y), e(y)⟫`, the second derivative of
`t ↦ f(π(y)+t e(y))`. -/
def hessQ (G : ReachFrame S τ ω) (H : E d → (E d →L[ℝ] E d)) (y : E d) (s : ℝ) : ℝ :=
  @inner ℝ _ _ (H (G.proj y + s • G.nres y) (G.nres y)) (G.nres y)

/-- `f` is differentiable along the normal segment: the segment lies in `U`. -/
theorem differentiableAt_on_normal_segment (G : ReachFrame S τ ω)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω)) :
    ∀ y ∈ halfTube S ω, ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ f (G.proj y + s • G.nres y) := by
  intro y hy s hs
  have hmem := normal_segment_mem_halfTube G hy hs.1 hs.2
  exact (hf_diff _ hmem).differentiableAt ((halfTube_isOpen S ω).mem_nhds hmem)

/-- `hessQ` really is the second directional derivative: it is the derivative of
`t ↦ ⟪∇f(p+tu), u⟫`.  This is the chain rule applied to the Hessian. -/
theorem hasDerivAt_hessQ (G : ReachFrame S τ ω)
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x) :
    ∀ y ∈ halfTube S ω, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ =>
          @inner ℝ _ _ (gradient f (G.proj y + t • G.nres y)) (G.nres y))
        (hessQ G H y s) s := by
  intro y hy s hs
  have hmem := normal_segment_mem_halfTube G hy hs.1 hs.2
  have hcurve : HasDerivAt (fun t : ℝ => G.proj y + t • G.nres y) (G.nres y) s := by
    simpa using ((hasDerivAt_id s).smul_const (G.nres y)).const_add (G.proj y)
  have hg0 : HasDerivAt (gradient f ∘ fun t : ℝ => G.proj y + t • G.nres y)
      (H (G.proj y + s • G.nres y) (G.nres y)) s :=
    (hHess _ hmem).comp_hasDerivAt s hcurve
  have hg : HasDerivAt (fun t : ℝ => gradient f (G.proj y + t • G.nres y))
      (H (G.proj y + s • G.nres y) (G.nres y)) s := hg0
  have hc : HasDerivAt (fun _ : ℝ => G.nres y) 0 s := hasDerivAt_const s _
  simpa [hessQ] using HasDerivAt.inner ℝ hg hc

/-- **(A4) contracted along the normal segment.**  `|Q(s)-Q(t)| ≤ L_H‖u‖³|s-t|`.
This is the only place (A4) is used. -/
theorem hessQ_lipschitz (G : ReachFrame S τ ω)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω,
      ‖H x - H z‖ ≤ LH * ‖x - z‖) :
    ∀ y ∈ halfTube S ω, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |hessQ G H y s - hessQ G H y t| ≤ LH * ‖G.nres y‖ ^ 3 * |s - t| := by
  intro y hy s hs t ht
  have hms := normal_segment_mem_halfTube G hy hs.1 hs.2
  have hmt := normal_segment_mem_halfTube G hy ht.1 ht.2
  have hdrw : (G.proj y + s • G.nres y) - (G.proj y + t • G.nres y)
      = (s - t) • G.nres y := by rw [sub_smul]; abel
  have hop : ‖H (G.proj y + s • G.nres y) - H (G.proj y + t • G.nres y)‖
      ≤ LH * (|s - t| * ‖G.nres y‖) := by
    have h := hHlip _ hms _ hmt
    rwa [hdrw, norm_smul, Real.norm_eq_abs] at h
  calc |hessQ G H y s - hessQ G H y t|
      = |@inner ℝ _ _
          ((H (G.proj y + s • G.nres y) - H (G.proj y + t • G.nres y)) (G.nres y))
          (G.nres y)| := by
        simp [hessQ, sub_apply, inner_sub_left]
    _ ≤ ‖(H (G.proj y + s • G.nres y) - H (G.proj y + t • G.nres y)) (G.nres y)‖
          * ‖G.nres y‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖H (G.proj y + s • G.nres y) - H (G.proj y + t • G.nres y)‖
          * ‖G.nres y‖) * ‖G.nres y‖ := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((LH * (|s - t| * ‖G.nres y‖)) * ‖G.nres y‖) * ‖G.nres y‖ := by gcongr
    _ = LH * ‖G.nres y‖ ^ 3 * |s - t| := by ring

/-- `Q` is continuous on `[0,1]`, being Lipschitz there. -/
theorem continuousOn_hessQ (G : ReachFrame S τ ω)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω,
      ‖H x - H z‖ ≤ LH * ‖x - z‖) :
    ∀ y ∈ halfTube S ω, ContinuousOn (hessQ G H y) (Icc (0 : ℝ) 1) := by
  intro y hy
  have hlip : LipschitzOnWith (Real.toNNReal (LH * ‖G.nres y‖ ^ 3)) (hessQ G H y)
      (Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro s hs t ht
    rw [Real.dist_eq, Real.dist_eq]
    refine le_trans (hessQ_lipschitz G hHlip y hy s hs t ht) ?_
    have hc : LH * ‖G.nres y‖ ^ 3 ≤ ((LH * ‖G.nres y‖ ^ 3).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal']; exact le_max_left _ _
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  exact hlip.continuousOn

/-- **(P2) at the base point.**  `Q(0) = ⟪∇²f(p)u,u⟫ ≥ μ‖u‖²`, because
`u = e(y)` is normal to `T_pS` — that is `ReachFrame.tang_normal`.  This is the
only place (A2) is used. -/
theorem hessQ_zero_ge (G : ReachFrame S τ ω)
    (hnormalhess : ∀ p ∈ S, ∀ u : E d, G.tang p u = 0 →
      mu * ‖u‖ ^ 2 ≤ @inner ℝ _ _ (H p u) u) :
    ∀ y ∈ halfTube S ω, mu * ‖G.nres y‖ ^ 2 ≤ hessQ G H y 0 := by
  intro y hy
  have hperp : G.tang (G.proj y) (G.nres y) = 0 := G.tang_normal y hy
  simpa [hessQ] using hnormalhess _ (G.proj_mem y hy) (G.nres y) hperp

/-- (A4) in the exact shape Lemma 3 consumes: `|Q(s)-Q(0)| ≤ L_H‖u‖³s`. -/
theorem hessQ_lip_zero (G : ReachFrame S τ ω)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω,
      ‖H x - H z‖ ≤ LH * ‖x - z‖) :
    ∀ y ∈ halfTube S ω, ∀ s ∈ Icc (0 : ℝ) 1,
      |hessQ G H y s - hessQ G H y 0| ≤ LH * ‖G.nres y‖ ^ 3 * s := by
  intro y hy s hs
  have h := hessQ_lipschitz G hHlip y hy s hs 0 (by constructor <;> norm_num)
  rwa [sub_zero, abs_of_nonneg hs.1] at h

/-- **The curvature entry of the radius.**  `L_H τ ≤ μ` says the half-reach tube
is contained in `{L_H·dist(·,S) ≤ μ/2}`, the region on which Lemma 3 holds. -/
theorem curvature_budget (_G : ReachFrame S τ ω) (hLH : 0 ≤ LH) (hcurv : LH * ω ≤ mu) :
    ∀ y ∈ halfTube S ω, LH * Metric.infDist y S ≤ mu / 2 := by
  intro y hy
  have hylt : Metric.infDist y S < ω / 2 := hy
  nlinarith

/-- **Quadratic growth, derived.**  This is `Basin.growth_on_halfTube`, i.e.
Lemma 3 (growth bound), fed from (A2)+(A4); it is the `hQG` of the assembly verbatim, at the
constant `5μ/12` that Lemma 3 (growth bound) delivers and that `Basin.cg = √(12/5)`
encodes. -/
theorem growth_of_hess (G : ReachFrame S τ ω)
    (hLH : 0 ≤ LH)
    (hS : S = argminSet f) (hbdd : BddBelow (Set.range f))
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    (hnormalhess : ∀ p ∈ S, ∀ u : E d, G.tang p u = 0 →
      mu * ‖u‖ ^ 2 ≤ @inner ℝ _ _ (H p u) u)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω,
      ‖H x - H z‖ ≤ LH * ‖x - z‖)
    (hcurv : LH * ω ≤ mu) :
    ∀ y ∈ halfTube S ω,
      5 * mu / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f := by
  have h := growth_on_halfTube (G := G) (f := f) (mu := mu) (LH := LH)
    (Q := hessQ G H)
    (fun y hy => fStar_eq_of_mem_argmin hbdd (by rw [← hS]; exact G.proj_mem y hy))
    (fun y hy => grad_zero_on_argmin hS _ (G.proj_mem y hy))
    (differentiableAt_on_normal_segment G hf_diff)
    (hasDerivAt_hessQ G hHess) (continuousOn_hessQ G hHlip)
    (hessQ_zero_ge G hnormalhess) (hessQ_lip_zero G hHlip)
    (curvature_budget G hLH hcurv)
  intro y hy
  have := h y hy
  linarith

/-- **Strong aiming, derived.**  This is `Basin.aiming_on_halfTube`, i.e.
Lemma 3 (aiming bound), fed from (A2)+(A4); it is the `haim` of the assembly at the paper's
`μ̄ = (1-θ)μ = μ/2` with `θ = 1/2`, which Lemma 3 (aiming bound) supplies because
`μ/2 ≤ 2μ/3`. -/
theorem aiming_of_hess (G : ReachFrame S τ ω) (hmu : 0 < mu)
    (hLH : 0 ≤ LH)
    (hS : S = argminSet f) (hbdd : BddBelow (Set.range f))
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    (hnormalhess : ∀ p ∈ S, ∀ u : E d, G.tang p u = 0 →
      mu * ‖u‖ ^ 2 ≤ @inner ℝ _ _ (H p u) u)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω,
      ‖H x - H z‖ ≤ LH * ‖x - z‖)
    (hcurv : LH * ω ≤ mu) :
    ∀ y ∈ halfTube S ω,
      @inner ℝ _ _ (gradient f y) (G.nres y)
        ≥ f y - fStar f + mu / 2 / 2 * ‖G.nres y‖ ^ 2 := by
  have h := aiming_on_halfTube (G := G) (f := f) (mu := mu) (LH := LH)
    (mubar := mu / 2) (Q := hessQ G H)
    (fun y hy => fStar_eq_of_mem_argmin hbdd (by rw [← hS]; exact G.proj_mem y hy))
    (fun y hy => grad_zero_on_argmin hS _ (G.proj_mem y hy))
    (differentiableAt_on_normal_segment G hf_diff)
    (hasDerivAt_hessQ G hHess) (continuousOn_hessQ G hHlip)
    (hessQ_zero_ge G hnormalhess) (hessQ_lip_zero G hHlip)
    (curvature_budget G hLH hcurv) (by linarith)
  intro y hy
  have := h y hy
  simp only [ge_iff_le] at this ⊢
  linarith

end Derive

/-! ## Theorem 1 with growth and aiming derived -/

set_option maxHeartbeats 1000000 in
-- the final `exact` re-elaborates the whole assembly chain
/-- **Theorem 1 of the paper, with quadratic growth and strong aiming derived
from (A2) and (A4) rather than assumed.**

The hypothesis list is exactly (A1)–(A4), the setting, the tuning, the two
radius entries, and the paper's distance condition `dist(x₀,S) ≤ r`.  None of
`hQG`, `haim`, `hhess` or the Lyapunov entry condition appears: they are
produced inside the proof by `Basin.growth_of_hess` and
`Basin.aiming_of_hess` (Lemma 3 of the paper), by
`Basin.chord_lower_of_hess` at `ε = μ/2`, and by
`Basin.lyap_zero_le_of_dist` (the initialization bound (5)).

The modulus reaching the assembly is `μ` itself: the growth constant `5μ/12` of Lemma 3
is exactly what `hQG` asks for, so `a' = √(μ/L) = κ^{-1/2}` and `μ̄ = μ/2` are
the paper's own tuning, and the reach entry is the paper's `14500 r ≤ a'τ`,
i.e. `r ≤ τ₀/(14500√κ)`. -/
theorem basin_theorem_frame (G : ReachFrame S τ ω)
    {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {L : ℝ≥0}
    {η ρ Lc SL μ LH ap r : ℝ} {x₀ : E d}
    -- ## the parameter tuning
    (hLcL : Lc = (L : ℝ)) (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL)
    (hetaLc : η * Lc = 1) (hmu : 0 < μ) (hmuLc : μ ≤ Lc)
    (hapdef : ap = Real.sqrt (μ * η)) (hap1 : ap ≤ 1)
    (hrho : ρ = (1 - ap / Real.sqrt 2) / (1 + ap / Real.sqrt 2))
    -- ## the setting: `S = argmin f`, `f⋆ = inf f > -∞`
    (hS : S = argminSet f) (hbdd : BddBelow (Set.range f))
    -- ## (A3): `∇f` is `L`-Lipschitz on `U = halfTube S ω`
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    -- ## `f` is `C²` on `U`, with Hessian `H`
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    -- ## (A2), through (P1)–(P2): the Polyak–Łojasiewicz inequality on `U`
    (hPL : ∀ x ∈ halfTube S ω, 2 * μ * (f x - fStar f) ≤ ‖gradient f x‖ ^ 2)
    -- ## (A4): `∇²f` is `L_H`-Lipschitz on `U`
    (hLH : 0 ≤ LH)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω,
      ‖H x - H z‖ ≤ LH * ‖x - z‖)
    -- ## the radius: curvature entry `L_H ω ≤ μ`, reach entry `14500 r ≤ a'τ`
    (hcurv : LH * ω ≤ μ)
    -- ## the frame's tangent projector is the projector onto Federer's tangent cone
    (hspec : ∀ p ∈ S, Federer.OrthogonalProjectionOntoFedererTangentCone S p (G.tang p))
    -- ## (R2): the tangent-space variation bound
    (hvar : ∀ p ∈ S, ∀ q ∈ S, ‖p - q‖ < ω → ‖G.tang p - G.tang q‖ ≤ ‖p - q‖ / τ)
    (hr : 0 ≤ r) (hrad : 14500 * r ≤ ap * τ) (hdomrad : 84 * r ≤ ap * ω)
    -- ## the entry condition, in the paper's form: `dist(x₀,S) ≤ r`
    (hx₀ : x₀ ∈ halfTube S ω)
    (hdist : Metric.infDist x₀ S ≤ r) :
    ∀ n : ℕ,
      (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x ∈ halfTube S ω ∧
      look f η ρ (⟨x₀, 0⟩ : NesterovState d) n ∈ halfTube S ω ∧
      f (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x - fStar f
        ≤ 2 * (1 - (1 - 1 / 2) * (ap / Real.sqrt 2)) ^ n * (f x₀ - fStar f) := by
  have hLpos : 0 < (L : ℝ) := hLcL ▸ hLc
  -- ## (0) the normal Hessian bound (P2)
  have hnormalhess := normalhess_of_pl (H := H) (LH := LH) (mu := μ) G hspec hS hbdd
    hf_diff hHess hHlip hmu hPL
  -- ## (i) growth and aiming, from (A2)+(A4) — Lemma 3
  have hQG := growth_of_hess G hLH hS hbdd hf_diff hHess hnormalhess hHlip hcurv
  have haim := aiming_of_hess G hmu hLH hS hbdd hf_diff hHess hnormalhess hHlip hcurv
  -- ## (ii) the chord hypothesis (6) at `ε = μ/2`, from (A2)+(A4)
  have hhess := chord_lower_of_hess G hS hf_diff hHess hLH hHlip hcurv
  -- ## scalar preliminaries
  have hη : 0 < η := by nlinarith
  have hmueta : (0:ℝ) ≤ μ * η := by positivity
  have hap0 : 0 < ap := by rw [hapdef]; exact Real.sqrt_pos.mpr (by positivity)
  have hapsq : ap ^ 2 = μ * η := by rw [hapdef, Real.sq_sqrt hmueta]
  have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs2nn : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2pos : (0:ℝ) < Real.sqrt 2 := by nlinarith
  have hs2u : Real.sqrt 2 ≤ 2 := by nlinarith
  -- ## (iii) the tuning inequality for `ε = μ/2`:  `(μ/2)·η ≤ a = a'/√2`
  have hε_pos : (0:ℝ) < μ / 2 := by linarith
  have hε : μ / 2 * η ≤ ap / Real.sqrt 2 := by
    rw [le_div_iff₀ hs2pos]
    have hrw : μ / 2 * η * Real.sqrt 2 = ap ^ 2 * Real.sqrt 2 / 2 := by
      rw [show μ / 2 * η * Real.sqrt 2 = μ * η * Real.sqrt 2 / 2 by ring, ← hapsq]
    rw [hrw]
    have hA : 0 ≤ ap ^ 2 * (2 - Real.sqrt 2) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have hB : ap ^ 2 ≤ ap := by
      nlinarith [mul_nonneg hap0.le (by linarith : (0:ℝ) ≤ 1 - ap)]
    nlinarith [hA, hB]
  -- ## (iv) the Lyapunov entry condition, from the paper's `dist(x₀,S) ≤ r`
  have hsmusq : (ap / Real.sqrt 2 * SL) ^ 2 = μ / 2 := by
    rw [mul_pow, div_pow, hapsq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), hSL]
    linear_combination (μ / 2) * hetaLc
  have hL0 : basinLyap G f (ap / Real.sqrt 2 * SL) (lam (ap / Real.sqrt 2)) η ρ
      (⟨x₀, 0⟩ : NesterovState d) 0 ≤ Lc * r ^ 2 :=
    lyap_zero_le_of_dist G f L x₀ hLpos hLcL hS hf_diff hf_lip hbdd hQG
      (by rw [hsmusq]; linarith) hx₀ hdist
  exact basin_paper_radius (G := G) (μ := μ) (mubar := μ / 2) (ε := μ / 2)
    hLcL hLc hSL hSLpos hetaLc hmu hmuLc (by ring)
    hapdef hap1 hrho hS hf_diff hf_lip hbdd hQG haim hhess hε_pos hε hvar hr hrad
    hdomrad hx₀ hL0

/-! ## The rate in the paper's exponential form -/

set_option maxHeartbeats 1000000 in
-- the rate corollary re-instantiates the whole chain
/-- **Theorem 1 with the paper's exponential rate.**  Composing `basin_theorem_frame`
with `Basin.basin_paper_rate` at `θ = 1/2` replaces the geometric factor by
the paper's closed form: with the condition number `κ = L/μ`,

`f(x_n) - f⋆ ≤ 2·exp(-n/(3√κ))·(f(x₀)-f⋆)`.

The exponent is `(1-θ)a = a'/(2√2) = 1/(2√2·√κ) = 0.35355…/√κ ≥ 1/(3√κ)`, which
is where the paper's `3` comes from.  Like `basin_theorem_frame`, it assumes only
(A1)–(A4), the tuning, the two radius entries and `dist(x₀,S) ≤ r`. -/
theorem basin_theorem_exp_frame (G : ReachFrame S τ ω)
    {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {L : ℝ≥0}
    {η ρ Lc SL μ LH ap r kap : ℝ} {x₀ : E d}
    -- ## the parameter tuning
    (hLcL : Lc = (L : ℝ)) (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL)
    (hetaLc : η * Lc = 1) (hmu : 0 < μ) (hmuLc : μ ≤ Lc)
    -- ## the condition number
    (hkap : kap = Lc / μ)
    (hapdef : ap = Real.sqrt (μ * η)) (hap1 : ap ≤ 1)
    (hrho : ρ = (1 - ap / Real.sqrt 2) / (1 + ap / Real.sqrt 2))
    -- ## the setting: `S = argmin f`, `f⋆ = inf f > -∞`
    (hS : S = argminSet f) (hbdd : BddBelow (Set.range f))
    -- ## (A3): `∇f` is `L`-Lipschitz on `U = halfTube S ω`
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    -- ## `f` is `C²` on `U`, with Hessian `H`
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    -- ## (A2), through (P1)–(P2): the Polyak–Łojasiewicz inequality on `U`
    (hPL : ∀ x ∈ halfTube S ω, 2 * μ * (f x - fStar f) ≤ ‖gradient f x‖ ^ 2)
    -- ## (A4): `∇²f` is `L_H`-Lipschitz on `U`
    (hLH : 0 ≤ LH)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω,
      ‖H x - H z‖ ≤ LH * ‖x - z‖)
    -- ## the radius: curvature entry `L_H ω ≤ μ`, reach entry `14500 r ≤ a'τ`
    (hcurv : LH * ω ≤ μ)
    -- ## the frame's tangent projector is the projector onto Federer's tangent cone
    (hspec : ∀ p ∈ S, Federer.OrthogonalProjectionOntoFedererTangentCone S p (G.tang p))
    -- ## (R2): the tangent-space variation bound
    (hvar : ∀ p ∈ S, ∀ q ∈ S, ‖p - q‖ < ω → ‖G.tang p - G.tang q‖ ≤ ‖p - q‖ / τ)
    (hr : 0 ≤ r) (hrad : 14500 * r ≤ ap * τ) (hdomrad : 84 * r ≤ ap * ω)
    -- ## the entry condition, in the paper's form: `dist(x₀,S) ≤ r`
    (hx₀ : x₀ ∈ halfTube S ω)
    (hdist : Metric.infDist x₀ S ≤ r) :
    ∀ n : ℕ,
      (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x ∈ halfTube S ω ∧
      look f η ρ (⟨x₀, 0⟩ : NesterovState d) n ∈ halfTube S ω ∧
      f (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x - fStar f
        ≤ 2 * Real.exp (-(n : ℝ) / (3 * Real.sqrt kap)) * (f x₀ - fStar f) := by
  have main := basin_theorem_frame G hLcL hLc hSL hSLpos hetaLc hmu hmuLc hapdef hap1
    hrho hS hbdd hf_diff hf_lip hHess hPL hLH hHlip
    hcurv hspec hvar hr hrad hdomrad hx₀ hdist
  -- scalar preliminaries
  have hkap0 : 0 < kap := by rw [hkap]; exact div_pos hLc hmu
  have hsk : 0 < Real.sqrt kap := Real.sqrt_pos.mpr hkap0
  have hsne : Real.sqrt kap ≠ 0 := ne_of_gt hsk
  have hs2 : (1.41421356:ℝ) ≤ Real.sqrt 2 := lb_le_sqrt_two
  have hs2pos : (0:ℝ) < Real.sqrt 2 := by linarith
  have hap0 : 0 ≤ ap := by rw [hapdef]; exact Real.sqrt_nonneg _
  have hale1 : ap / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one hs2pos]; linarith
  -- `√(1-θ) = √2/2` at `θ = 1/2`
  have hhalf : Real.sqrt (1 - 1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
    have h : (1 - 1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
    rw [h, Real.sqrt_sq (by positivity)]
  -- `μη = 1/κ`, hence `a' = κ^{-1/2}`
  have hmueta : μ * η = 1 / kap := by
    rw [hkap]
    field_simp
    linear_combination hetaLc
  have hapk : ap = 1 / Real.sqrt kap := by
    rw [hapdef, hmueta, one_div, Real.sqrt_inv, one_div]
  -- `a = a'/√2 = √(1-θ)/√κ`
  have ha : ap / Real.sqrt 2 = Real.sqrt (1 - 1 / 2 : ℝ) / Real.sqrt kap := by
    have hd1 : Real.sqrt kap * Real.sqrt 2 ≠ 0 := mul_ne_zero hsne (ne_of_gt hs2pos)
    have hd2 : (2:ℝ) * Real.sqrt kap ≠ 0 := ne_of_gt (by linarith)
    rw [hapk, hhalf, div_div, div_div, div_eq_div_iff hd1 hd2]
    linear_combination (-Real.sqrt kap) *
      Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  -- the paper's rate, and `1/(2√2) ≥ 1/3`
  have hrate := basin_paper_rate (th := (1/2 : ℝ)) (a := ap / Real.sqrt 2)
    (kap := kap) (by norm_num) (by norm_num) (div_nonneg hap0 hs2pos.le)
    hale1 hkap0 ha
  have hexp : ∀ n : ℕ,
      Real.exp (-((1 - 1/2 : ℝ) * Real.sqrt (1 - 1/2 : ℝ) / Real.sqrt kap * (n:ℝ)))
        ≤ Real.exp (-(n : ℝ) / (3 * Real.sqrt kap)) := by
    intro n
    apply Real.exp_le_exp.mpr
    have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have hu : (0:ℝ) ≤ (n:ℝ) / Real.sqrt kap := div_nonneg hn hsk.le
    have hA : -(n : ℝ) / (3 * Real.sqrt kap)
        = -(1/3) * ((n:ℝ) / Real.sqrt kap) := by field_simp
    have hB : (1 - 1/2 : ℝ) * Real.sqrt (1 - 1/2 : ℝ) / Real.sqrt kap * (n:ℝ)
        = (Real.sqrt 2 / 4) * ((n:ℝ) / Real.sqrt kap) := by
      rw [hhalf]; field_simp; ring
    rw [hA, hB]
    -- `1/3 ≤ √2/4`: this is the paper's `3`
    have hc : (1:ℝ) / 3 ≤ Real.sqrt 2 / 4 := by linarith
    linarith [mul_le_mul_of_nonneg_right hc hu]
  -- assemble
  have hgap : 0 ≤ f x₀ - fStar f := sub_nonneg.mpr (ciInf_le hbdd _)
  intro n
  refine ⟨(main n).1, (main n).2.1, ?_⟩
  have hstep : (1 - (1 - 1/2 : ℝ) * (ap / Real.sqrt 2)) ^ n * (f x₀ - fStar f)
      ≤ Real.exp (-(n : ℝ) / (3 * Real.sqrt kap)) * (f x₀ - fStar f) :=
    mul_le_mul_of_nonneg_right (le_trans (hrate n) (hexp n)) hgap
  calc f (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x - fStar f
      ≤ 2 * (1 - (1 - 1 / 2) * (ap / Real.sqrt 2)) ^ n * (f x₀ - fStar f) :=
        (main n).2.2
    _ = 2 * ((1 - (1 - 1/2 : ℝ) * (ap / Real.sqrt 2)) ^ n * (f x₀ - fStar f)) := by
        ring
    _ ≤ 2 * (Real.exp (-(n : ℝ) / (3 * Real.sqrt kap)) * (f x₀ - fStar f)) := by
        linarith
    _ = 2 * Real.exp (-(n : ℝ) / (3 * Real.sqrt kap)) * (f x₀ - fStar f) := by ring

end Basin

end
