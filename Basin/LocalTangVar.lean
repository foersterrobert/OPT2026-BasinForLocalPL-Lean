import Basin.GraphChart
import Basin.AngleGap

/-!
# The local tangent-variation estimate, with no loss

`Basin.tang_var_sharp` (`Basin/GraphChart.lean`) bounds the frame rotation
inside one chart by

  `‖P_p - P_q‖ ≤ (1 + δ/(1-δ)) / (τ(1-κ²)) · ‖p-q‖`,

where `δ` and `κ` are both `O(chart radius)`.  Every hypothesis constraining the
chart radius is an *upper* bound on it, so the radius may be taken as small as
one likes, and the constant may be pushed to `(1+ε)/τ` for any `ε > 0`, at the
cost of shrinking the range of separations on which the estimate is valid.

That is the content of `Basin.exists_local_tang_var` below, and it is the form
the gluing argument needs.

**Why `ε` must be sent to `0` before gluing, not after.**  Gluing a bound with a
fixed `(1+ε)` along a curve of length `ℓ` gives `(1+ε)ℓ/τ`, and `ℓ ≥ ‖p-q‖`
always.  For the composite to land on `‖p-q‖/τ` the slack has to be beaten by
the concavity of `sin`, which contributes a relative `x²/24` with
`x = ‖p-q‖/τ` — and `x` ranges down to `0`.  No fixed `ε > 0` survives that.
Sending `ε → 0` at fixed endpoints, which is legitimate because `p` and `q` are
held while the partition refines, is what makes the final constant exactly `1`.
-/

noncomputable section

open scoped Topology NNReal RealInnerProductSpace

namespace Basin

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

set_option maxHeartbeats 1000000 in
-- the chart radius is a five-fold `min`; unfolding it in every side condition
-- is what costs the budget
/-- **The local estimate at any prescribed loss.**  For every `ε > 0` there is a
separation `σ > 0` below which the frame rotation obeys `(1+ε)‖p-q‖/τ`.

The crude global bound `hvar` (Davis–Kahan, constant `α = L_H/μ`) enters only to
make the chart exist; it does not appear in the conclusion. -/
theorem exists_local_tang_var (G : ReachFrame S τ ω) {α : ℝ}
    (hα : 0 ≤ α)
    (hvar : ∀ a ∈ S, ∀ b ∈ S, ‖G.tang a - G.tang b‖ ≤ α * ‖a - b‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ p ∈ S, ∀ q ∈ S, ‖q - p‖ < σ →
      ‖G.tang p - G.tang q‖ ≤ (1 + ε) / τ * ‖q - p‖ := by
  have hτ : 0 < τ := G.tau_pos
  have hω : 0 < ω := G.om_pos
  -- the scale that controls both `δ` and `κ`
  set C : ℝ := α + 1 / τ with hCdef
  have hC : 0 < C := by rw [hCdef]; positivity
  -- the chart radius
  set r : ℝ := min (min (1 / (2 * (α + 1))) (ω / 8))
      (min (τ / 8) (min (1 / (2 * C)) (2 * ε / (9 * C * (1 + ε))))) with hrdef
  have hr : 0 < r := by
    rw [hrdef]
    refine lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hr1 : r ≤ 1 / (2 * (α + 1)) := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr2 : r ≤ ω / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr3 : r ≤ τ / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr4 : r ≤ 1 / (2 * C) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr5 : r ≤ 2 * ε / (9 * C * (1 + ε)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  -- `α r ≤ 1/2`
  have hαr : α * r ≤ 1 / 2 := by
    have h : r * (2 * (α + 1)) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]; exact hr1
    nlinarith [hα, hr.le]
  -- `ρ = r + α r² ≤ 3r/2`
  set ρ : ℝ := r + α * r ^ 2 with hρdef
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; positivity
  have hρle : ρ ≤ 3 * r / 2 := by
    rw [hρdef]
    nlinarith [hαr, hr.le]
  -- the two chart parameters, and their common bound `t = (3/2) r C`
  set δ : ℝ := α * ρ with hδdef
  set κ : ℝ := ρ / τ + δ with hκdef
  set t : ℝ := 3 * r * C / 2 with htdef
  have ht0 : 0 ≤ t := by rw [htdef]; positivity
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have hδt : δ ≤ t := by
    rw [hδdef, htdef, hCdef]
    have h1 : α * ρ ≤ α * (3 * r / 2) := mul_le_mul_of_nonneg_left hρle hα
    have h2 : α * (3 * r / 2) ≤ 3 * r * (α + 1 / τ) / 2 := by
      have : (0:ℝ) < 1 / τ := by positivity
      nlinarith [hr.le]
    linarith
  have hκ0 : 0 ≤ κ := by rw [hκdef]; positivity
  have hκt : κ ≤ t := by
    have h1 : ρ / τ ≤ (3 * r / 2) / τ := by gcongr
    have h2 : (3 * r / 2) / τ = 3 * r * (1 / τ) / 2 := by field_simp
    have h3 : δ ≤ 3 * r * α / 2 := by
      rw [hδdef]
      nlinarith [mul_le_mul_of_nonneg_left hρle hα]
    rw [h2] at h1
    rw [hκdef, htdef, hCdef]
    linarith
  -- `t < 1/3`
  have ht3 : t ≤ 3 / 4 := by
    rw [htdef]
    have h : r * (2 * C) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]; exact hr4
    nlinarith [hr.le, hC]
  have htsmall : 3 * t * (1 + ε) ≤ ε := by
    rw [htdef]
    have h : r * (9 * C * (1 + ε)) ≤ 2 * ε := by
      rw [← le_div_iff₀ (by positivity)]; exact hr5
    nlinarith [hr.le, hC, hε]
  have ht13 : t < 1 / 3 := by nlinarith [htsmall, hε, ht0]
  have hδ1 : δ < 1 := by linarith
  have hκ1 : κ < 1 := by linarith
  -- the chart hypotheses on the radius
  have hrω : ρ < ω / 2 := by nlinarith [hρle, hr2, hω]
  have hrτ : 2 * ρ < τ := by nlinarith [hρle, hr3, hτ]
  -- the local radius on which the chart estimate is valid
  refine ⟨(r - α * r ^ 2) / 3, by nlinarith [hαr, hr.le], ?_⟩
  intro p hp q hq hpq
  have hmain := tang_var_sharp G hα hr hvar hαr hrω le_rfl hδ0 hδ1 le_rfl hκ0 hκ1
    hrτ hp hq hpq
  refine le_trans hmain ?_
  -- the constant: `(1 + δ/(1-δ))/(τ(1-κ²)) ≤ (1+ε)/τ`
  have hd : 0 < 1 - δ := by linarith
  have hksq : κ ^ 2 ≤ t ^ 2 := by nlinarith [hκ0, hκt]
  have hk : 0 < 1 - κ ^ 2 := by nlinarith [ht3, hκ0, hκt]
  -- `1 ≤ (1+ε)(1-δ)(1-κ²)`, the whole content of the constant
  have hstep1 : t + t ^ 2 - t ^ 3 ≤ 3 * t := by nlinarith [ht0, ht3]
  have hstep2 : (1 + ε) * (t + t ^ 2 - t ^ 3) ≤ (1 + ε) * (3 * t) :=
    mul_le_mul_of_nonneg_left hstep1 (by linarith)
  have hstep3 : (1 + ε) * (3 * t) ≤ ε := by nlinarith [htsmall]
  have hprod0 : 1 ≤ (1 + ε) * ((1 - t) * (1 - t ^ 2)) := by nlinarith [hstep2, hstep3]
  have hmono : (1 - t) * (1 - t ^ 2) ≤ (1 - δ) * (1 - κ ^ 2) :=
    mul_le_mul (by linarith) (by linarith) (by nlinarith [ht3, ht0]) (by linarith)
  have hprod : 1 ≤ (1 + ε) * ((1 - δ) * (1 - κ ^ 2)) := by
    nlinarith [hprod0, hmono, hε]
  have hcoef : (1 + δ / (1 - δ)) / (τ * (1 - κ ^ 2)) ≤ (1 + ε) / τ := by
    have hrw : 1 + δ / (1 - δ) = 1 / (1 - δ) := by
      field_simp; ring
    rw [hrw, div_le_div_iff₀ (by positivity) hτ, div_mul_eq_mul_div,
      div_le_iff₀ hd]
    nlinarith [hprod, hτ]
  exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)

end Basin

end
