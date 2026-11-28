import Basin.Geometry
import Basin.GWArith

/-!
# the smoothness layer

The three facts about an `L`-smooth objective that this development's coercivity needs,
all proved here from scratch:

* `norm_grad_le_L_nres` — `‖∇f(x)‖ ≤ L‖e_x‖`, because `∇f` vanishes on `S`;
* `segment_mem_halfTube` — the descent segment stays in the working tube;
* `grad_sq_le_two_L_gap` — **the descent bound** `‖∇f(x)‖² ≤ 2L(f(x)-f⋆)`.

The last one is the reason this development's coercivity constants are `O(1)`.  The route
through `‖∇f(x)‖ ≤ L‖x-y‖` alone would cost a factor `√κ` in `K_w` and `K_h`,
hence a factor `κ` in `C_E`, turning the printable radius from `τ₀κ^{-1/2}` into
`τ₀κ^{-3/2}` and destroying the paper's central claim.  It does not exist
anywhere in the frozen-frame approach, so it is built here.
-/

noncomputable section

open scoped NNReal

namespace Basin

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

/-- The gradient vanishes on the solution set: a six-line consequence of
`IsLocalMin.gradient_eq_zero`, proved here directly. -/
theorem grad_zero_on_argmin {f : E d → ℝ} {S : Set (E d)}
    (hS : S = argminSet f) : ∀ x ∈ S, gradient f x = 0 := by
  intro x hx
  have hmin : ∀ y, f x ≤ f y := by
    have h := hx; rw [hS] at h; exact h
  have hlocmin : IsLocalMin f x := Filter.Eventually.of_forall hmin
  simp only [gradient, hlocmin.fderiv_eq_zero, map_zero]

/-- The working tube is open. -/
theorem halfTube_isOpen (S : Set (E d)) (ω : ℝ) : IsOpen (halfTube S ω) :=
  isOpen_lt (Metric.continuous_infDist_pt S) continuous_const

/-- Points of `S` lie in the tube. -/
theorem mem_halfTube_of_mem (hω : 0 < ω) {p : E d} (hp : p ∈ S) :
    p ∈ halfTube S ω := by
  simp only [halfTube, openMetricTube, Set.mem_ofPred_eq,
    Metric.infDist_zero_of_mem hp]
  linarith

/-- **`‖∇f(x)‖ ≤ L‖e_x‖`.**  The gradient vanishes on `S`, so `L`-Lipschitzness
of `∇f` measures it against the normal residual. -/
theorem norm_grad_le_L_nres (G : ReachFrame S τ ω) (f : E d → ℝ) (L : ℝ≥0)
    (hS : S = argminSet f)
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    (x : E d) (hx : x ∈ halfTube S ω) :
    ‖gradient f x‖ ≤ (L : ℝ) * ‖G.nres x‖ := by
  have hpS : G.proj x ∈ S := G.proj_mem x hx
  have hp : G.proj x ∈ halfTube S ω := mem_halfTube_of_mem G.om_pos hpS
  have hzero : gradient f (G.proj x) = 0 :=
    grad_zero_on_argmin hS _ hpS
  have h := hf_lip.dist_le_mul x hx (G.proj x) hp
  rw [dist_eq_norm, dist_eq_norm, hzero, sub_zero] at h
  simpa [ReachFrame.nres] using h

/-- The descent segment `[x, x - (1/L)∇f(x)]` stays in the tube provided the
normal residual is below `τ/4`. -/
theorem segment_mem_halfTube (G : ReachFrame S τ ω) (f : E d → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hS : S = argminSet f)
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    (x : E d) (hx : x ∈ halfTube S ω) (hsmall : ‖G.nres x‖ < ω / 4)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    x + t • (-(((1 : ℝ) / (L : ℝ)) • gradient f x)) ∈ halfTube S ω := by
  have hg : ‖gradient f x‖ ≤ (L : ℝ) * ‖G.nres x‖ :=
    norm_grad_le_L_nres G f L hS hf_lip x hx
  have hstep : ‖t • (-(((1 : ℝ) / (L : ℝ)) • gradient f x))‖ ≤ ‖G.nres x‖ := by
    rw [norm_smul, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ht0, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (L : ℝ))]
    have h1 : (1 / (L : ℝ)) * ‖gradient f x‖ ≤ ‖G.nres x‖ := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hL]
      linarith [hg]
    nlinarith [norm_nonneg (gradient f x), h1, ht1, ht0,
      mul_nonneg (by positivity : (0:ℝ) ≤ 1 / (L:ℝ)) (norm_nonneg (gradient f x))]
  have hdx : Metric.infDist x S = ‖G.nres x‖ := (G.proj_dist x hx).symm
  have hle : Metric.infDist (x + t • (-(((1 : ℝ) / (L : ℝ)) • gradient f x))) S
      ≤ Metric.infDist x S + ‖t • (-(((1 : ℝ) / (L : ℝ)) • gradient f x))‖ := by
    have := Metric.infDist_le_infDist_add_dist
      (x := x + t • (-(((1 : ℝ) / (L : ℝ)) • gradient f x))) (y := x) (s := S)
    simpa [dist_eq_norm] using this
  simp only [halfTube, openMetricTube, Set.mem_ofPred_eq]
  rw [hdx] at hle
  linarith [hle, hstep, hsmall]

/-- **The descent bound.**  `‖∇f(x)‖² ≤ 2L(f(x) - f⋆)`.

This is the standard consequence of the descent lemma, and it is what keeps
`K_w` and `K_h` dimensionless and `κ`-free. -/
theorem grad_sq_le_two_L_gap (G : ReachFrame S τ ω) (f : E d → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    (hbdd : BddBelow (Set.range f))
    (x : E d) (hx : x ∈ halfTube S ω) (hsmall : ‖G.nres x‖ < ω / 4) :
    ‖gradient f x‖ ^ 2 ≤ 2 * (L : ℝ) * (f x - fStar f) := by
  have hdesc := lsmooth_descent_at f L hL (halfTube_isOpen S ω) hf_diff hf_lip x hx
    (segment_mem_halfTube G f L hL hS hf_lip x hx hsmall) (1 / (L : ℝ)) rfl
  have hlow : fStar f ≤ f (x - (1 / (L : ℝ)) • gradient f x) :=
    ciInf_le hbdd _
  have hkey : 1 / (L : ℝ) / 2 * ‖gradient f x‖ ^ 2 ≤ f x - fStar f := by
    linarith [hdesc, hlow]
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hL
  calc ‖gradient f x‖ ^ 2 = 2 * (L : ℝ) * (1 / (L : ℝ) / 2 * ‖gradient f x‖ ^ 2) := by
        field_simp
    _ ≤ 2 * (L : ℝ) * (f x - fStar f) :=
        mul_le_mul_of_nonneg_left hkey (by linarith)

end Basin

end
