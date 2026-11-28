import Basin.NormalExpansion
import Basin.Smooth
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# the chord hypothesis (6), derived from (A2)+(A4)

`Basin.basin_theorem_frame` still carries one second-order hypothesis that the paper
does not assume, namely

```
hhess : ∀ y ∈ U, ∀ z ∈ U, ⟪∇f(y), y-z⟫ ≥ f(y) - f(z) - (ε/2)‖y-z‖²
```

the "almost convexity along tube chords" of (6).  This file removes it: it
is a *consequence* of the same two inputs the rest of the second-order theory
runs on — the Hessian field `H = ∇²f` and its `L_H`-Lipschitzness (A4) — plus
the elementary fact that the Hessian is positive semidefinite at a minimizer.
No new analytic hypothesis is introduced, and `ε = μ/2` comes out of the
curvature entry `L_H τ ≤ μ` of the radius, exactly the entry `basin_theorem_frame`
already pays for.

The three results, in dependency order:

* `hess_psd_at_argmin` — `⟪∇²f(p)u,u⟫ ≥ 0` for `p ∈ S = argmin f` and *every*
  `u`, not just normal ones.  This is the second-order necessary condition for
  a minimum; it is proved here from the two integral identities of
  `NormalExpansion.lean` and a limit `t → 0⁺`, not assumed.
* `hess_lower_on_halfTube` — `⟪∇²f(w)u,u⟫ ≥ -(μ/2)‖u‖²` at every tube point,
  by transporting the previous bound from `π(w)` to `w` along (A4) and paying
  `L_H·dist(w,S) ≤ μ/2`, the curvature entry of the radius.
* `chord_lower_of_hess` — the chord hypothesis itself, at `ε = μ/2`, from the
  second identity of Lemma 3 applied to the chord `[z,y]` instead of the normal
  segment.

## Why the segment machinery is redeveloped here

`Basin.hessQ` and its four companions in `Theorem.lean` are specialised to the
*normal* segment `π(y) + s·e(y)`.  The three results below live on arbitrary
segments — a shrinking segment `p + s·(t·u)` in the first, the chord
`z + s·(y-z)` in the third — so `segQ` below is the same construction for a
general base point and direction, with the same four side conditions
(`hasDerivAt_segQ`, `segQ_lipschitz`, `continuousOn_segQ`, and differentiability
of `f` along the segment).  The two integral identities themselves,
`integral_one_sub_mul_second_deriv` and `integral_mul_second_deriv`, are already
stated for arbitrary `g, g', Q` and are reused verbatim.
-/

noncomputable section

open Set MeasureTheory intervalIntegral

namespace Basin

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

/-! ## Elementary integrability and integration helpers

The corresponding helpers in `NormalExpansion.lean` are `private`, so the two
lines they occupy are repeated here rather than exported from there. -/

theorem intIntegrable01 {φ : ℝ → ℝ} (h : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    IntervalIntegrable φ volume 0 1 :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)])

/-- `∫₀¹ (c₀ + c₁s + c₂s²) ds = c₀ + c₁/2 + c₂/3`. -/
theorem integral_poly2 (c0 c1 c2 : ℝ) :
    ∫ s in (0 : ℝ)..1, (c0 + c1 * s + c2 * s ^ 2) = c0 + c1 / 2 + c2 / 3 := by
  have hd : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ => c0 * t + c1 * t ^ 2 / 2 + c2 * t ^ 3 / 3)
        (c0 + c1 * s + c2 * s ^ 2) s := by
    intro s
    have e1 : HasDerivAt (fun t : ℝ => t) 1 s := hasDerivAt_id s
    have e2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have e3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * s ^ 2) s := by
      simpa using hasDerivAt_pow 3 s
    have h := ((e1.const_mul c0).add ((e2.const_mul c1).div_const 2)).add
      ((e3.const_mul c2).div_const 3)
    convert h using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ => c0 + c1 * s + c2 * s ^ 2) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h := integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => c0 * t + c1 * t ^ 2 / 2 + c2 * t ^ 3 / 3)
    (f' := fun s : ℝ => c0 + c1 * s + c2 * s ^ 2) (a := 0) (b := 1)
    (fun s _ => hd s) hint
  rw [h]
  norm_num

/-- An affine *upper* bound on `Q` integrated against `(1-s)`:
`∫₀¹ (1-s)Q ≤ c/2 + b/6` when `Q(s) ≤ c + bs`. -/
theorem integral_one_sub_upper {Q : ℝ → ℝ} {c b : ℝ}
    (hQ : ContinuousOn Q (Icc (0 : ℝ) 1))
    (hub : ∀ s ∈ Icc (0 : ℝ) 1, Q s ≤ c + b * s) :
    (∫ s in (0 : ℝ)..1, (1 - s) * Q s) ≤ c / 2 + b / 6 := by
  have hcalc : ∫ s in (0 : ℝ)..1, (1 - s) * (c + b * s) = c / 2 + b / 6 := by
    have hrw : (fun s : ℝ => (1 - s) * (c + b * s))
        = fun s : ℝ => c + (b - c) * s + (-b) * s ^ 2 := by funext s; ring
    rw [hrw, integral_poly2]; ring
  rw [← hcalc]
  refine integral_mono_on (by norm_num) ?_
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  · exact intIntegrable01 (((continuous_const.sub continuous_id).continuousOn).mul hQ)
  · intro s hs
    have h1 : (0 : ℝ) ≤ 1 - s := by simpa using hs.2
    exact mul_le_mul_of_nonneg_left (hub s hs) h1

/-- A constant *lower* bound on `Q` integrated against `s`:
`∫₀¹ sQ ≥ c/2` when `Q(s) ≥ c`. -/
private theorem integral_mul_lower_const {Q : ℝ → ℝ} {c : ℝ}
    (hQ : ContinuousOn Q (Icc (0 : ℝ) 1))
    (hlb : ∀ s ∈ Icc (0 : ℝ) 1, c ≤ Q s) :
    c / 2 ≤ ∫ s in (0 : ℝ)..1, s * Q s := by
  have hcalc : ∫ s in (0 : ℝ)..1, s * c = c / 2 := by
    have hrw : (fun s : ℝ => s * c) = fun s : ℝ => 0 + c * s + 0 * s ^ 2 := by
      funext s; ring
    rw [hrw, integral_poly2]; ring
  rw [← hcalc]
  refine integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_ ?_
  · exact intIntegrable01 (continuous_id.continuousOn.mul hQ)
  · intro s hs
    exact mul_le_mul_of_nonneg_left (hlb s hs) hs.1

/-! ## The second directional derivative along an arbitrary segment

`Basin.hessQ` is `segQ` at `p = π(y)`, `v = e(y)`.  The four facts below are
`hasDerivAt_hessQ`, `hessQ_lipschitz` and `continuousOn_hessQ` of
`Theorem.lean`, generalised to a segment `[p, p+v]` whose membership in the
tube is supplied as a hypothesis rather than deduced from `ReachFrame`. -/

/-- `Q_{p,v}(s) = ⟪∇²f(p+s·v) v, v⟫`, the second derivative of `t ↦ f(p+t·v)`. -/
def segQ (H : E d → (E d →L[ℝ] E d)) (p v : E d) (s : ℝ) : ℝ :=
  @inner ℝ _ _ (H (p + s • v) v) v

/-- A segment issuing from a point of `S` and shorter than `ω/2` stays in the
working tube. -/
theorem seg_mem_halfTube {p v : E d} (hp : p ∈ S)
    (hv : ‖v‖ < ω / 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    p + s • v ∈ halfTube S ω := by
  have h1 : Metric.infDist (p + s • v) S ≤ dist (p + s • v) p :=
    Metric.infDist_le_dist_of_mem hp
  have h2 : dist (p + s • v) p = s * ‖v‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs0]
  have h3 : s * ‖v‖ ≤ ‖v‖ := by nlinarith [norm_nonneg v]
  simp only [halfTube, openMetricTube, Set.mem_ofPred_eq]
  rw [h2] at h1
  linarith

/-- `segQ` really is the second directional derivative along `[p, p+v]`: it is
the derivative of `t ↦ ⟪∇f(p+tv), v⟫`.  This is `hasDerivAt_hessQ` for a general
segment. -/
theorem hasDerivAt_segQ {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {p v : E d}
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + s • v ∈ halfTube S ω) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => @inner ℝ _ _ (gradient f (p + t • v)) v) (segQ H p v s) s := by
  intro s hs
  have hmem := hseg s hs
  have hcurve : HasDerivAt (fun t : ℝ => p + t • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add p
  have hg0 : HasDerivAt (gradient f ∘ fun t : ℝ => p + t • v)
      (H (p + s • v) v) s := (hHess _ hmem).comp_hasDerivAt s hcurve
  have hg : HasDerivAt (fun t : ℝ => gradient f (p + t • v)) (H (p + s • v) v) s := hg0
  have hc : HasDerivAt (fun _ : ℝ => v) 0 s := hasDerivAt_const s _
  simpa [segQ] using HasDerivAt.inner ℝ hg hc

/-- **(A4) contracted along `[p, p+v]`.**  `|Q(s)-Q(t)| ≤ L_H‖v‖³|s-t|`.  This is
`hessQ_lipschitz` for a general segment. -/
theorem segQ_lipschitz {H : E d → (E d →L[ℝ] E d)} {LH : ℝ} {p v : E d}
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω, ‖H x - H z‖ ≤ LH * ‖x - z‖)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + s • v ∈ halfTube S ω) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |segQ H p v s - segQ H p v t| ≤ LH * ‖v‖ ^ 3 * |s - t| := by
  intro s hs t ht
  have hms := hseg s hs
  have hmt := hseg t ht
  have hdrw : (p + s • v) - (p + t • v) = (s - t) • v := by rw [sub_smul]; abel
  have hop : ‖H (p + s • v) - H (p + t • v)‖ ≤ LH * (|s - t| * ‖v‖) := by
    have h := hHlip _ hms _ hmt
    rwa [hdrw, norm_smul, Real.norm_eq_abs] at h
  calc |segQ H p v s - segQ H p v t|
      = |@inner ℝ _ _ ((H (p + s • v) - H (p + t • v)) v) v| := by
        simp [segQ, sub_apply, inner_sub_left]
    _ ≤ ‖(H (p + s • v) - H (p + t • v)) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖H (p + s • v) - H (p + t • v)‖ * ‖v‖) * ‖v‖ := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((LH * (|s - t| * ‖v‖)) * ‖v‖) * ‖v‖ := by gcongr
    _ = LH * ‖v‖ ^ 3 * |s - t| := by ring

/-- `segQ` is continuous on `[0,1]`, being Lipschitz there. -/
theorem continuousOn_segQ {H : E d → (E d →L[ℝ] E d)} {LH : ℝ} {p v : E d}
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω, ‖H x - H z‖ ≤ LH * ‖x - z‖)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + s • v ∈ halfTube S ω) :
    ContinuousOn (segQ H p v) (Icc (0 : ℝ) 1) := by
  have hlip : LipschitzOnWith (Real.toNNReal (LH * ‖v‖ ^ 3)) (segQ H p v)
      (Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro s hs t ht
    rw [Real.dist_eq, Real.dist_eq]
    refine le_trans (segQ_lipschitz hHlip hseg s hs t ht) ?_
    have hc : LH * ‖v‖ ^ 3 ≤ ((LH * ‖v‖ ^ 3).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal']; exact le_max_left _ _
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  exact hlip.continuousOn

/-- `f` is differentiable along a segment contained in the (open) tube. -/
theorem differentiableAt_on_seg {f : E d → ℝ} {p v : E d}
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + s • v ∈ halfTube S ω) :
    ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (p + s • v) := fun s hs =>
  (hf_diff _ (hseg s hs)).differentiableAt ((halfTube_isOpen S ω).mem_nhds (hseg s hs))

/-! ## The second-order necessary condition at a minimizer -/

section PSD

variable {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {LH mu : ℝ}

/-- **The finite-`v` form of the second-order necessary condition.**  For
`p ∈ S = argmin f` and a displacement `v` shorter than `ω/2`,

`⟪∇²f(p)v,v⟫ ≥ -L_H‖v‖³/3`.

Proof: `∫₀¹(1-s)Q(s)ds = f(p+v) - f(p) ≥ 0` by the first identity of Lemma 3
(`integral_one_sub_mul_second_deriv`, whose hypothesis `g'(0)=0` is
`∇f(p)=0`), while (A4) gives `Q(s) ≤ Q(0) + L_H‖v‖³s`, so
`0 ≤ Q(0)/2 + L_H‖v‖³/6`. -/
private theorem hess_diag_lower
    (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω, ‖H x - H z‖ ≤ LH * ‖x - z‖)
    {p : E d} (hp : p ∈ S) {v : E d} (hv : ‖v‖ < ω / 2) :
    -(LH * ‖v‖ ^ 3 / 3) ≤ @inner ℝ _ _ (H p v) v := by
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + s • v ∈ halfTube S ω := fun s hs =>
    seg_mem_halfTube hp hv hs.1 hs.2
  have hgrad0 : gradient f p = 0 := grad_zero_on_argmin hS p hp
  have hmin : ∀ y, f p ≤ f y := by
    have h := hp; rw [hS] at h; exact h
  -- the three side conditions of the first identity of Lemma 3
  have hg : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => f (p + t • v))
        (@inner ℝ _ _ (gradient f (p + s • v)) v) s := fun s hs =>
    hasDerivAt_restrict (differentiableAt_on_seg hf_diff hseg s hs)
  have hg' := hasDerivAt_segQ (f := f) (H := H) hHess hseg
  have hQc := continuousOn_segQ (H := H) (LH := LH) hHlip hseg
  have hg'0 : @inner ℝ _ _ (gradient f (p + (0 : ℝ) • v)) v = 0 := by
    simp [hgrad0]
  have hid : (∫ s in (0 : ℝ)..1, (1 - s) * segQ H p v s)
      = f (p + (1 : ℝ) • v) - f (p + (0 : ℝ) • v) :=
    integral_one_sub_mul_second_deriv
      (g := fun t : ℝ => f (p + t • v))
      (g' := fun t : ℝ => @inner ℝ _ _ (gradient f (p + t • v)) v)
      (Q := segQ H p v) hg hg' hQc hg'0
  rw [one_smul, zero_smul, add_zero] at hid
  -- (d): `p` minimizes `f`, so the integral is nonnegative
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..1, (1 - s) * segQ H p v s := by
    rw [hid]; linarith [hmin (p + v)]
  -- (e)+(f): (A4) gives an affine upper bound, integrated against `(1-s)`
  have hub : ∀ s ∈ Icc (0 : ℝ) 1,
      segQ H p v s ≤ segQ H p v 0 + (LH * ‖v‖ ^ 3) * s := by
    intro s hs
    have h := segQ_lipschitz hHlip hseg s hs 0 ⟨le_refl 0, by norm_num⟩
    have h2 := (abs_le.mp h).2
    rw [sub_zero, abs_of_nonneg hs.1] at h2
    linarith
  have hupper := integral_one_sub_upper hQc hub
  have hQ0 : segQ H p v 0 = @inner ℝ _ _ (H p v) v := by
    simp [segQ]
  rw [hQ0] at hupper
  linarith [le_trans hnonneg hupper]

/-- **RESULT 1: the Hessian is positive semidefinite at a minimizer.**
`⟪∇²f(p)u,u⟫ ≥ 0` for every `p ∈ S = argmin f` and every direction `u`.

This is the second-order necessary condition, proved rather than assumed: the
finite-`v` bound `hess_diag_lower` is applied to `v = t·u`, giving
`⟪∇²f(p)u,u⟫ ≥ -L_H t‖u‖³/3` for every small `t > 0`, and `t → 0⁺` is taken
through `le_of_forall_sub_le`. -/
theorem hess_psd_at_argmin (G : ReachFrame S τ ω)
    (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    (hLH : 0 ≤ LH)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω, ‖H x - H z‖ ≤ LH * ‖x - z‖) :
    ∀ p ∈ S, ∀ u : E d, 0 ≤ @inner ℝ _ _ (H p u) u := by
  intro p hp u
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  have hτ : 0 < τ := G.tau_pos
  have hω : 0 < ω := G.om_pos
  have hωτ : ω ≤ τ := G.om_le
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hcube : (0 : ℝ) ≤ LH * ‖u‖ ^ 3 := mul_nonneg hLH (by positivity)
  refine le_of_forall_sub_le ?_
  intro ε hε
  -- the scale at which the cubic remainder is below `ε`, and the segment still fits
  have hden : (0 : ℝ) < LH * ‖u‖ ^ 3 + 1 := by linarith
  set t : ℝ := min (3 * ε / (LH * ‖u‖ ^ 3 + 1)) (ω / (4 * ‖u‖)) with htdef
  have hta : t ≤ 3 * ε / (LH * ‖u‖ ^ 3 + 1) := min_le_left _ _
  have htb : t ≤ ω / (4 * ‖u‖) := min_le_right _ _
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  -- the displacement `t·u` is short enough for `hess_diag_lower`
  have hnv : ‖t • u‖ = t * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hshort : ‖t • u‖ < ω / 2 := by
    rw [hnv]
    have h1 : t * ‖u‖ ≤ ω / (4 * ‖u‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right htb (norm_nonneg u)
    have h2 : ω / (4 * ‖u‖) * ‖u‖ = ω / 4 := by
      field_simp
    linarith
  have hkey := hess_diag_lower hS hf_diff hHess hHlip hp hshort
  -- `Q(0) = t²⟪∇²f(p)u,u⟫` and `‖t·u‖³ = t³‖u‖³`
  have hin : @inner ℝ _ _ (H p (t • u)) (t • u)
      = t ^ 2 * @inner ℝ _ _ (H p u) u := by
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hnv, hin] at hkey
  -- divide by `t² > 0`
  have ht2 : (0 : ℝ) < t ^ 2 := pow_pos ht 2
  have hstep : t ^ 2 * 0
      ≤ t ^ 2 * (@inner ℝ _ _ (H p u) u + LH * t * ‖u‖ ^ 3 / 3) := by
    have heq : t ^ 2 * (@inner ℝ _ _ (H p u) u + LH * t * ‖u‖ ^ 3 / 3)
        = t ^ 2 * @inner ℝ _ _ (H p u) u + LH * (t * ‖u‖) ^ 3 / 3 := by ring
    rw [mul_zero, heq]
    linarith
  have hdiv : (0 : ℝ) ≤ @inner ℝ _ _ (H p u) u + LH * t * ‖u‖ ^ 3 / 3 :=
    le_of_mul_le_mul_left hstep ht2
  -- the remainder is below `ε`
  have hrem : LH * t * ‖u‖ ^ 3 / 3 ≤ ε := by
    have h1 : LH * ‖u‖ ^ 3 * t ≤ (LH * ‖u‖ ^ 3 + 1) * t := by nlinarith [ht.le]
    have h2 : (LH * ‖u‖ ^ 3 + 1) * t
        ≤ (LH * ‖u‖ ^ 3 + 1) * (3 * ε / (LH * ‖u‖ ^ 3 + 1)) :=
      mul_le_mul_of_nonneg_left hta hden.le
    have h3 : (LH * ‖u‖ ^ 3 + 1) * (3 * ε / (LH * ‖u‖ ^ 3 + 1)) = 3 * ε := by
      field_simp
    linarith
  linarith

end PSD

/-! ## The Hessian lower bound on the whole tube -/

section Tube

variable {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {LH mu : ℝ}

/-- **RESULT 2: `⟪∇²f(w)u,u⟫ ≥ -(μ/2)‖u‖²` on the working tube.**

At `w ∈ U` put `p = π(w) ∈ S`.  `hess_psd_at_argmin` gives `⟪∇²f(p)u,u⟫ ≥ 0`,
and (A4) transports it to `w` at a cost `L_H‖w-p‖‖u‖² = L_H·dist(w,S)‖u‖²`,
which the curvature entry `L_H τ ≤ μ` caps at `(μ/2)‖u‖²` — the same arithmetic
as `Basin.curvature_budget`, inlined here so that this file is *below*
`Basin/Theorem.lean` in the import graph. -/
theorem hess_lower_on_halfTube (G : ReachFrame S τ ω)
    (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    (hLH : 0 ≤ LH)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω, ‖H x - H z‖ ≤ LH * ‖x - z‖)
    (hcurv : LH * ω ≤ mu) :
    ∀ w ∈ halfTube S ω, ∀ u : E d,
      -(mu / 2) * ‖u‖ ^ 2 ≤ @inner ℝ _ _ (H w u) u := by
  intro w hw u
  have hpS : G.proj w ∈ S := G.proj_mem w hw
  have hpU : G.proj w ∈ halfTube S ω := mem_halfTube_of_mem G.om_pos hpS
  have hpsd : 0 ≤ @inner ℝ _ _ (H (G.proj w) u) u :=
    hess_psd_at_argmin G hS hf_diff hHess hLH hHlip _ hpS u
  have hsplit : @inner ℝ _ _ (H w u) u - @inner ℝ _ _ (H (G.proj w) u) u
      = @inner ℝ _ _ ((H w - H (G.proj w)) u) u := by
    simp [sub_apply, inner_sub_left]
  have habs : |@inner ℝ _ _ ((H w - H (G.proj w)) u) u|
      ≤ ‖H w - H (G.proj w)‖ * ‖u‖ ^ 2 := by
    calc |@inner ℝ _ _ ((H w - H (G.proj w)) u) u|
        ≤ ‖(H w - H (G.proj w)) u‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖H w - H (G.proj w)‖ * ‖u‖) * ‖u‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖H w - H (G.proj w)‖ * ‖u‖ ^ 2 := by ring
  have hop : ‖H w - H (G.proj w)‖ ≤ LH * Metric.infDist w S := by
    have h := hHlip w hw (G.proj w) hpU
    rwa [G.proj_dist w hw] at h
  have hbud : LH * Metric.infDist w S ≤ mu / 2 := by
    have hwlt : Metric.infDist w S < ω / 2 := hw
    nlinarith
  have hu2 : (0 : ℝ) ≤ ‖u‖ ^ 2 := sq_nonneg _
  have hcost : ‖H w - H (G.proj w)‖ * ‖u‖ ^ 2 ≤ mu / 2 * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_trans hop hbud) hu2
  linarith [(abs_le.mp habs).1, hcost, hpsd, hsplit]

/-! ## The chord hypothesis (6) -/

/-- **RESULT 3: the chord hypothesis, derived.**  For `y, z` in the tube whose
connecting segment stays in the tube,

`⟪∇f(y), y-z⟫ ≥ f(y) - f(z) - ((μ/2)/2)‖y-z‖²`.

This is exactly the `hhess` hypothesis of `Basin.basin_theorem_frame` at `ε = μ/2`,
now a theorem.  Proof: the *second* identity of Lemma 3
(`integral_mul_second_deriv`) applied to the chord `s ↦ z + s(y-z)` reads
`∫₀¹ sQ(s)ds = ⟪∇f(y),y-z⟫ - (f(y)-f(z))`, and `hess_lower_on_halfTube` bounds
`Q(s) ≥ -(μ/2)‖y-z‖²` at every point of the chord, hence
`∫₀¹ sQ ≥ -((μ/2)/2)‖y-z‖²`. -/
theorem chord_lower_of_hess (G : ReachFrame S τ ω)
    (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    (hLH : 0 ≤ LH)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω, ‖H x - H z‖ ≤ LH * ‖x - z‖)
    (hcurv : LH * ω ≤ mu) :
    ∀ y ∈ halfTube S ω, ∀ z ∈ halfTube S ω,
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → z + t • (y - z) ∈ halfTube S ω) →
      @inner ℝ _ _ (gradient f y) (y - z)
        ≥ f y - f z - (mu / 2) / 2 * ‖y - z‖ ^ 2 := by
  intro y _ z _ hseg'
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, z + s • (y - z) ∈ halfTube S ω := fun s hs =>
    hseg' s hs.1 hs.2
  have hzy : z + (y - z) = y := by abel
  -- the three side conditions of the second identity of Lemma 3
  have hg : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => f (z + t • (y - z)))
        (@inner ℝ _ _ (gradient f (z + s • (y - z))) (y - z)) s := fun s hs =>
    hasDerivAt_restrict (differentiableAt_on_seg hf_diff hseg s hs)
  have hg' := hasDerivAt_segQ (f := f) (H := H) hHess hseg
  have hQc := continuousOn_segQ (H := H) (LH := LH) hHlip hseg
  have hid : (∫ s in (0 : ℝ)..1, s * segQ H z (y - z) s)
      = @inner ℝ _ _ (gradient f (z + (1 : ℝ) • (y - z))) (y - z)
        - (f (z + (1 : ℝ) • (y - z)) - f (z + (0 : ℝ) • (y - z))) :=
    integral_mul_second_deriv
      (g := fun t : ℝ => f (z + t • (y - z)))
      (g' := fun t : ℝ => @inner ℝ _ _ (gradient f (z + t • (y - z))) (y - z))
      (Q := segQ H z (y - z)) hg hg' hQc
  rw [one_smul, zero_smul, add_zero, hzy] at hid
  -- RESULT 2 along the chord
  have hlb : ∀ s ∈ Icc (0 : ℝ) 1,
      -(mu / 2) * ‖y - z‖ ^ 2 ≤ segQ H z (y - z) s := by
    intro s hs
    simp only [segQ]
    exact hess_lower_on_halfTube G hS hf_diff hHess hLH hHlip hcurv _ (hseg s hs) (y - z)
  have hint := integral_mul_lower_const hQc hlb
  rw [hid] at hint
  simp only [ge_iff_le]
  linarith

end Tube

end Basin

end
