import Basin.MainTheorem
import Basin.Smooth
import Basin.GWArith

/-!
# the entry condition: from `dist(x₀,S) ≤ r` to `L₀ ≤ L_c r²`

The headline theorem of `Basin/MainTheorem.lean` is initialized by the
*Lyapunov* entry condition `hL0 : basinLyap … ≤ L_c r²`, whereas the paper's
Theorem 1 is initialized by the *distance* condition `dist(x₀,S) ≤ r_⋆`.  This
file supplies the missing bridge, which is the remaining half of the initialization bound (5):

* `gap_le_half_L_dist_sq` — the smoothness half.  The nearest point `π(x)` is a
  global minimizer, so `∇f(π(x)) = 0` and `f(π(x)) = f⋆`; the quadratic upper
  bound along the *normal segment* `[π(x), x]` therefore carries no first-order
  term at all and reads `f(x) - f⋆ ≤ (L/2)·dist(x,S)²`.  The segment never
  leaves the tube because each of its points is at distance at most `dist(x,S)`
  from `S`.

* `lyap_zero_le_of_dist` — the assembly.  At `v₀ = 0` the Lyapunov value is
  `L₀ = (f(x₀)-f⋆) + (μ̄/2)‖e₀‖²`; quadratic growth turns the second summand
  into another copy of the first, and the smoothness half then turns
  `2(f(x₀)-f⋆)` into `L·dist(x₀,S)² ≤ L r²`.

The only arithmetic input is the paper's constant sandwich
`μ̄/2 ≤ 5μ/12` (i.e. `θ ≥ 1/6`) together with `L_c = L`.  Neither `η`, `ρ` nor
`λ` enters: at `v₀ = 0` the Lyapunov function does not see them.
-/

noncomputable section

open scoped Topology NNReal

namespace Basin

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

/-! ## A minimizer realizes `f⋆` -/

/-- A global minimizer realizes the infimal value.  (A three-line copy of
`Basin.fStar_eq_of_mem_argmin`, kept local so that this file depends only on
`Basin.MainTheorem` and the smoothness layer.) -/
theorem fStar_eq_of_mem_argminSet {f : E d → ℝ} (hbdd : BddBelow (Set.range f))
    {x : E d} (hx : x ∈ argminSet f) : f x = fStar f :=
  le_antisymm (le_ciInf (fun y => hx y)) (ciInf_le hbdd x)

/-! ## The normal segment stays in the tube -/

/-- Every point of the segment `[π(x), x]` is at distance at most `dist(x,S)`
from `S`, hence stays in the working tube.  This is the domain entry of the
radius, in exactly the form the quadratic upper bound consumes it. -/
theorem normalSeg_mem_halfTube (G : ReachFrame S τ ω) {x : E d}
    (hx : x ∈ halfTube S ω) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    G.proj x + t • (x - G.proj x) ∈ halfTube S ω := by
  have hpS : G.proj x ∈ S := G.proj_mem x hx
  have hnu : ‖x - G.proj x‖ = Metric.infDist x S := G.proj_dist x hx
  have h1 : Metric.infDist (G.proj x + t • (x - G.proj x)) S
      ≤ dist (G.proj x + t • (x - G.proj x)) (G.proj x) :=
    Metric.infDist_le_dist_of_mem hpS
  have h2 : dist (G.proj x + t • (x - G.proj x)) (G.proj x)
      = t * ‖x - G.proj x‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht0]
  have h3 : t * ‖x - G.proj x‖ ≤ ‖x - G.proj x‖ := by
    nlinarith [norm_nonneg (x - G.proj x)]
  have h4 : Metric.infDist x S < ω / 2 := hx
  rw [hnu] at h2 h3
  simp only [halfTube, openMetricTube, Set.mem_ofPred_eq]
  linarith

/-! ## The smoothness half of the initialization bound (5) -/

set_option linter.unusedVariables false in
/-- **The smoothness half of the initialization bound (5).**  `f(x) - f⋆ ≤ (L/2)·dist(x,S)²` for
every `x` in the working tube.

The nearest point `p = π(x)` is a global minimizer, so `f(p) = f⋆` and
`∇f(p) = 0`; the quadratic upper bound along `[p, x]` therefore has no
first-order term, and `‖x - p‖ = dist(x,S)` by definition of a nearest-point
projection. -/
theorem gap_le_half_L_dist_sq (G : ReachFrame S τ ω) (f : E d → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    (hbdd : BddBelow (Set.range f))
    (x : E d) (hx : x ∈ halfTube S ω) :
    f x - fStar f ≤ (L : ℝ) / 2 * (Metric.infDist x S) ^ 2 := by
  have hpS : G.proj x ∈ S := G.proj_mem x hx
  have hpU : G.proj x ∈ halfTube S ω := mem_halfTube_of_mem G.om_pos hpS
  -- `π(x)` is a global minimizer: its gradient vanishes and its value is `f⋆`
  have hgrad : gradient f (G.proj x) = 0 := grad_zero_on_argmin hS _ hpS
  have hfp : f (G.proj x) = fStar f :=
    fStar_eq_of_mem_argminSet hbdd (by rw [← hS]; exact hpS)
  -- the quadratic upper bound along the normal segment
  have hqub := lsmooth_qub f L (halfTube_isOpen S ω) hf_diff hf_lip
    (G.proj x) (x - G.proj x) hpU
    (fun t ht0 ht1 => normalSeg_mem_halfTube G hx ht0 ht1)
  rw [hgrad, inner_zero_left] at hqub
  rw [show G.proj x + (x - G.proj x) = x from by abel, hfp,
    G.proj_dist x hx] at hqub
  linarith

/-! ## The entry condition -/

/-- **The initialization bound (5), entry condition.**  From the paper's
*distance* hypothesis
`dist(x₀,S) ≤ r` together with quadratic growth on the tube, the *Lyapunov*
entry condition `L₀ ≤ L_c r²` that `accelerated_basin` is initialized with.

`hmubar_le : smu²/2 ≤ 5μ/12` is the paper's `θ ≥ 1/6`, and `hLcL : L_c = L`
records that the trajectory is measured in the smoothness constant. -/
theorem lyap_zero_le_of_dist (G : ReachFrame S τ ω) (f : E d → ℝ) (L : ℝ≥0)
    {smu lamv η ρ Lc mu r : ℝ} (x₀ : E d)
    (hL : 0 < (L : ℝ)) (hLcL : Lc = (L : ℝ)) (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    (hbdd : BddBelow (Set.range f))
    (hQG : ∀ y ∈ halfTube S ω,
      5 * mu / 12 * (Metric.infDist y S) ^ 2 ≤ f y - fStar f)
    (hmubar_le : smu ^ 2 / 2 ≤ 5 * mu / 12)
    (hx₀ : x₀ ∈ halfTube S ω)
    (hdist : Metric.infDist x₀ S ≤ r) :
    basinLyap G f smu lamv η ρ ⟨x₀, 0⟩ 0 ≤ Lc * r ^ 2 := by
  have hD0 : (0 : ℝ) ≤ Metric.infDist x₀ S := Metric.infDist_nonneg
  -- the normal residual has length exactly `dist(x₀,S)`
  have hnres : ‖G.nres x₀‖ = Metric.infDist x₀ S := G.norm_nres_eq x₀ hx₀
  -- (i) quadratic growth absorbs the `(μ̄/2)‖e₀‖²` term into the gap
  have hqg : smu ^ 2 * (Metric.infDist x₀ S) ^ 2 / 2 ≤ f x₀ - fStar f := by
    have h1 : 5 * mu / 12 * (Metric.infDist x₀ S) ^ 2 ≤ f x₀ - fStar f :=
      hQG x₀ hx₀
    have h2 : 0 ≤ (5 * mu / 12 - smu ^ 2 / 2) * (Metric.infDist x₀ S) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith [h1, h2]
  -- (ii) smoothness turns twice the gap into `L·dist(x₀,S)² ≤ L r²`
  have hsm : 2 * (f x₀ - fStar f) ≤ Lc * r ^ 2 := by
    have h2 : f x₀ - fStar f ≤ (L : ℝ) / 2 * (Metric.infDist x₀ S) ^ 2 :=
      gap_le_half_L_dist_sq G f L hL hS hf_diff hf_lip hbdd x₀ hx₀
    have hDr : (Metric.infDist x₀ S) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ hD0 hdist 2
    have h3 : 0 ≤ (L : ℝ) * (r ^ 2 - (Metric.infDist x₀ S) ^ 2) :=
      mul_nonneg hL.le (by linarith)
    rw [hLcL]
    nlinarith [h2, h3]
  -- assemble through the identity `L₀ = (f(x₀)-f⋆) + smu²‖e₀‖²/2`
  rw [basinLyap_zero, hnres]
  linarith

end Basin

end
