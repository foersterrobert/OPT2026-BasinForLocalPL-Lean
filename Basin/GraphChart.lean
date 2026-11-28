import Basin.Chart
import Basin.SecondForm

/-!
# The chart of `S` over a tangent space, and the sharp tangent variation (R2)

`Basin.Chart` builds the chart: near `p ∈ S` the tangential projection is onto
(Brouwer) and injective, so `S` is locally a graph over `T_pS`.  This file turns
that graph into a *uniform second-order Taylor bound* — the hypothesis of
`Basin.SecondForm` — and reads off the conclusion.

The Taylor bound is Federer's proximal-normal inequality (R1) transported into
the chart.  Writing `Δ = Ψ(v') - Ψ(v)` and `m = P_{Ψ(v)}Δ`, (R1) says
`‖Δ - m‖ ≤ ‖Δ‖²/(2τ)`, and `m` lies on the graph of `A = graphOf P Q`; splitting
`Δ` into tangential and normal parts turns this into

`‖g(v') - g(v) - A (v' - v)‖ ≤ (1 + ‖A‖)/(2τ(1-κ²)) · ‖v' - v‖²`,

with `‖A‖` and `κ` both `O(diam/τ)`.  `TaylorBound.lipschitz_sharp` then makes
`A` Lipschitz with *twice* that constant, and `norm_proj_sub_le_graphOf` turns
`‖A‖` back into `‖P_p - P_q‖`.  The result is the *local* estimate
`‖P_p - P_q‖ ≤ (1 + O(diam/τ))‖p-q‖/τ` of `Basin.tang_var_sharp`, valid inside
one chart.  Its `O(diam/τ)` is driven to zero in `Basin.LocalTangVar`, and the
sharp global bound is then assembled in `Basin.TangVarSharp`.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace Basin

open Federer

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

set_option maxHeartbeats 1000000 in
-- (R1) is re-elaborated in the chart with four parameters open
/-- **(R1) in the chart is a uniform Taylor bound.** -/
theorem chart_taylorBound (G : ReachFrame S τ ω)
    {p : E d} (hp : p ∈ S) {Ψ : E d → E d} {R ρ δ κ : ℝ}
    (_hρ : 0 ≤ ρ)
    (hΨS : ∀ v : E d, ‖v‖ < R → Ψ v ∈ S)
    (hΨt : ∀ v : E d, ‖v‖ < R → G.tang p (Ψ v - p) = G.tang p v)
    (hΨρ : ∀ v : E d, ‖v‖ < R → ‖Ψ v - p‖ ≤ ρ)
    (hδv : ∀ v : E d, ‖v‖ < R → ‖G.tang p - G.tang (Ψ v)‖ ≤ δ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hκ : ρ / τ + δ ≤ κ) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    TaylorBound (fun v => Ψ v - p - G.tang p v)
      (fun v => graphOf (G.tang p) (G.tang (Ψ v)))
      ((1 + δ / (1 - δ)) / (2 * τ * (1 - κ ^ 2))) R := by
  have hτ : 0 < τ := G.tau_pos
  have hPs := G.tang_selfadj p hp
  have hPi := G.tang_idem p hp
  have hP1 : ‖G.tang p‖ ≤ 1 := norm_proj_le_one hPs hPi
  have hP1' : ‖(1 : E d →L[ℝ] E d) - G.tang p‖ ≤ 1 := norm_one_sub_proj_le_one hPs hPi
  have hκ2 : 0 < 1 - κ ^ 2 := by nlinarith
  have hδ1' : 0 < 1 - δ := by linarith
  intro v hvm v' hv'm
  have hv : ‖v‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hvm
  have hv' : ‖v'‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hv'm
  set P : E d →L[ℝ] E d := G.tang p with hPdef
  set q : E d := Ψ v with hq
  set q' : E d := Ψ v' with hq'
  set Q : E d →L[ℝ] E d := G.tang q with hQdef
  set A : E d →L[ℝ] E d := graphOf P Q with hAdef
  set Δ : E d := q' - q with hΔ
  have hqS : q ∈ S := hΨS v hv
  have hq'S : q' ∈ S := hΨS v' hv'
  have hQi := G.tang_idem q hqS
  have hPQ : ‖P - Q‖ ≤ δ := hδv v hv
  have hspec := graphOf_spec hPs hPi hQi hδ0 hPQ hδ1
  have hA : ‖A‖ ≤ δ / (1 - δ) := hspec.2.2
  have hA0 : 0 ≤ ‖A‖ := norm_nonneg _
  -- the tangential part of `Δ`
  have hPΔ : P Δ = P v' - P v := by
    have h1 : P (q' - p) = P v' := hΨt v' hv'
    have h2 : P (q - p) = P v := hΨt v hv
    have : Δ = (q' - p) - (q - p) := by rw [hΔ]; abel
    rw [this, map_sub, h1, h2]
  -- `‖Δ‖ ≤ 2ρ`
  have hΔle : ‖Δ‖ ≤ 2 * ρ := by
    have h1 : ‖q' - p‖ ≤ ρ := hΨρ v' hv'
    have h2 : ‖q - p‖ ≤ ρ := hΨρ v hv
    calc ‖Δ‖ = ‖(q' - p) - (q - p)‖ := by rw [hΔ]; congr 1; abel
      _ ≤ ‖q' - p‖ + ‖q - p‖ := norm_sub_le _ _
      _ ≤ 2 * ρ := by linarith
  -- (R1) at `q`
  have hF1 : ‖Δ - Q Δ‖ ≤ ‖Δ‖ ^ 2 / (2 * τ) := G.chord_normal q hqS q' hq'S
  set m : E d := Q Δ with hm
  have hQm : Q m = m := hQi Δ
  have hmg : m = P m + A (P m) := mem_graphOf hPi hPQ hδ1 hspec.1 hspec.2.1 hQm
  -- the normal part of `Δ` is small
  have hnormalP : ∀ u : E d, ((1 : E d →L[ℝ] E d) - P) (P u) = 0 := by
    intro u
    simp only [sub_apply, one_apply_eq_self, hPi, sub_self]
  have hNsplit : Δ - P Δ
      = ((1 : E d →L[ℝ] E d) - P) (Δ - m) + ((1 : E d →L[ℝ] E d) - P) ((Q - P) Δ) := by
    have h1 : ((1 : E d →L[ℝ] E d) - P) (Δ - m) + ((1 : E d →L[ℝ] E d) - P) m
        = ((1 : E d →L[ℝ] E d) - P) Δ := by rw [← map_add]; congr 1; abel
    have h2 : ((1 : E d →L[ℝ] E d) - P) m = ((1 : E d →L[ℝ] E d) - P) ((Q - P) Δ) := by
      have h3 : m = (Q - P) Δ + P Δ := by
        simp only [sub_apply, hm]; abel
      rw [h3, map_add, hnormalP, add_zero]
    rw [← h2, h1]
    simp only [sub_apply, one_apply_eq_self]
  have hN : ‖Δ - P Δ‖ ≤ κ * ‖Δ‖ := by
    have hb1 : ‖((1 : E d →L[ℝ] E d) - P) (Δ - m)‖ ≤ ‖Δ - m‖ := by
      have := ContinuousLinearMap.le_opNorm ((1 : E d →L[ℝ] E d) - P) (Δ - m)
      nlinarith [norm_nonneg (Δ - m), hP1']
    have hb2 : ‖((1 : E d →L[ℝ] E d) - P) ((Q - P) Δ)‖ ≤ δ * ‖Δ‖ := by
      have h1 := ContinuousLinearMap.le_opNorm ((1 : E d →L[ℝ] E d) - P) ((Q - P) Δ)
      have h2 := ContinuousLinearMap.le_opNorm (Q - P) Δ
      have h3 : ‖Q - P‖ ≤ δ := by rwa [norm_sub_rev]
      nlinarith [norm_nonneg ((Q - P) Δ), norm_nonneg Δ, hP1', norm_nonneg (Q - P)]
    have hb3 : ‖Δ - m‖ ≤ ρ / τ * ‖Δ‖ := by
      refine le_trans hF1 ?_
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * τ)]
      have : ρ / τ * ‖Δ‖ * (2 * τ) = 2 * ρ * ‖Δ‖ := by field_simp
      rw [this]
      nlinarith [hΔle, norm_nonneg Δ]
    have hb4 : ‖Δ - P Δ‖ ≤ ‖Δ - m‖ + δ * ‖Δ‖ := by
      rw [hNsplit]
      exact le_trans (norm_add_le _ _) (add_le_add hb1 hb2)
    nlinarith [hb3, hb4, norm_nonneg Δ, hκ]
  -- Pythagoras
  have hpyth : ‖Δ‖ ^ 2 = ‖P Δ‖ ^ 2 + ‖Δ - P Δ‖ ^ 2 := G.tang_ortho hp Δ
  have hD2 : ‖Δ‖ ^ 2 * (1 - κ ^ 2) ≤ ‖P Δ‖ ^ 2 := by
    nlinarith [hN, norm_nonneg Δ, norm_nonneg (Δ - P Δ), hpyth, hκ0]
  have hH : ‖P Δ‖ ≤ ‖v' - v‖ := by
    have h1 : P Δ = P (v' - v) := by rw [hPΔ, map_sub]
    rw [h1]
    have := ContinuousLinearMap.le_opNorm P (v' - v)
    nlinarith [norm_nonneg (v' - v), hP1]
  -- the Taylor quantity
  have hAfac : A (v' - v) = A (P Δ) := by
    have h1 : A (v' - v) = A (P (v' - v)) := (graphOf_proj hPi (v' - v)).symm
    rw [h1, hPΔ, map_sub]
  have hgoal : (Ψ v' - p - P v') - (Ψ v - p - P v) - A (v' - v) = (Δ - P Δ) - A (P Δ) := by
    rw [hAfac, hPΔ, hΔ, ← hq, ← hq']
    abel
  rw [hgoal]
  -- the graph decomposition of `m`
  have hsplit2 : (Δ - P Δ) - A (P Δ)
      = ((1 : E d →L[ℝ] E d) - P) (Δ - m) - A (P (Δ - m)) := by
    have h1 : ((1 : E d →L[ℝ] E d) - P) m = A (P m) := by
      simp only [sub_apply, one_apply_eq_self]
      exact sub_eq_of_eq_add' hmg
    have h2 : Δ - P Δ = ((1 : E d →L[ℝ] E d) - P) (Δ - m) + A (P m) := by
      rw [← h1, ← map_add, sub_add_cancel]
      rfl
    have h3 : A (P (Δ - m)) = A (P Δ) - A (P m) := by rw [map_sub, map_sub]
    rw [h2, h3]; abel
  rw [hsplit2]
  have hb1 : ‖((1 : E d →L[ℝ] E d) - P) (Δ - m)‖ ≤ ‖Δ - m‖ := by
    have := ContinuousLinearMap.le_opNorm ((1 : E d →L[ℝ] E d) - P) (Δ - m)
    nlinarith [norm_nonneg (Δ - m), hP1']
  have hb2 : ‖A (P (Δ - m))‖ ≤ ‖A‖ * ‖Δ - m‖ := by
    have h1 := ContinuousLinearMap.le_opNorm A (P (Δ - m))
    have h2 := ContinuousLinearMap.le_opNorm P (Δ - m)
    have h3 : ‖P (Δ - m)‖ ≤ ‖Δ - m‖ := by
      nlinarith [norm_nonneg (Δ - m), hP1, h2]
    calc ‖A (P (Δ - m))‖ ≤ ‖A‖ * ‖P (Δ - m)‖ := h1
      _ ≤ ‖A‖ * ‖Δ - m‖ := mul_le_mul_of_nonneg_left h3 hA0
  have hstep : ‖((1 : E d →L[ℝ] E d) - P) (Δ - m) - A (P (Δ - m))‖
      ≤ (1 + ‖A‖) * (‖Δ‖ ^ 2 / (2 * τ)) := by
    refine le_trans (norm_sub_le _ _) ?_
    calc ‖((1 : E d →L[ℝ] E d) - P) (Δ - m)‖ + ‖A (P (Δ - m))‖
        ≤ ‖Δ - m‖ + ‖A‖ * ‖Δ - m‖ := add_le_add hb1 hb2
      _ = (1 + ‖A‖) * ‖Δ - m‖ := by ring
      _ ≤ (1 + ‖A‖) * (‖Δ‖ ^ 2 / (2 * τ)) :=
          mul_le_mul_of_nonneg_left hF1 (by linarith)
  refine le_trans hstep ?_
  -- and the change of variables `‖Δ‖² ≤ ‖v'-v‖²/(1-κ²)`
  have hD2' : ‖Δ‖ ^ 2 ≤ ‖v' - v‖ ^ 2 / (1 - κ ^ 2) := by
    rw [le_div_iff₀ hκ2]
    have hsq : ‖P Δ‖ ^ 2 ≤ ‖v' - v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hH 2
    linarith [hD2, hsq]
  have hAle : 1 + ‖A‖ ≤ 1 + δ / (1 - δ) := by linarith
  have hApos : (0 : ℝ) ≤ 1 + δ / (1 - δ) := by positivity
  have hrw : (1 + δ / (1 - δ)) / (2 * τ * (1 - κ ^ 2)) * ‖v' - v‖ ^ 2
      = (1 + δ / (1 - δ)) * ((‖v' - v‖ ^ 2 / (1 - κ ^ 2)) / (2 * τ)) := by
    field_simp
  rw [hrw]
  have hstep2 : (1 + ‖A‖) * (‖Δ‖ ^ 2 / (2 * τ))
      ≤ (1 + δ / (1 - δ)) * (‖Δ‖ ^ 2 / (2 * τ)) :=
    mul_le_mul_of_nonneg_right hAle (by positivity)
  refine le_trans hstep2 ?_
  refine mul_le_mul_of_nonneg_left ?_ hApos
  gcongr

set_option maxHeartbeats 1000000 in
-- the Neumann inversion of the graph map is unfolded here
/-- **The sharp tangent-space variation (R2) inside a chart.**  Composing the
geometric Taylor bound with the sharp second-derivative estimate and reading the
graph map back as a gap between projectors. -/
theorem chart_tang_var (G : ReachFrame S τ ω)
    {p : E d} (hp : p ∈ S) {Ψ : E d → E d} {R ρ δ κ : ℝ} (hR : 0 < R)
    (hρ : 0 ≤ ρ)
    (hΨS : ∀ v : E d, ‖v‖ < R → Ψ v ∈ S)
    (hΨt : ∀ v : E d, ‖v‖ < R → G.tang p (Ψ v - p) = G.tang p v)
    (hΨρ : ∀ v : E d, ‖v‖ < R → ‖Ψ v - p‖ ≤ ρ)
    (hδv : ∀ v : E d, ‖v‖ < R → ‖G.tang p - G.tang (Ψ v)‖ ≤ δ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hκ : ρ / τ + δ ≤ κ) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hΨ0 : Ψ 0 = p)
    {w : E d} (hw : ‖w‖ < R / 3) :
    ‖G.tang p - G.tang (Ψ w)‖
      ≤ (1 + δ / (1 - δ)) / (τ * (1 - κ ^ 2)) * ‖w‖ := by
  have hτ : 0 < τ := G.tau_pos
  have hκ2 : 0 < 1 - κ ^ 2 := by nlinarith
  have hδ1' : 0 < 1 - δ := by linarith
  have hPs := G.tang_selfadj p hp
  have hPi := G.tang_idem p hp
  have htay := chart_taylorBound G hp hρ hΨS hΨt hΨρ hδv hδ0 hδ1 hκ hκ0 hκ1
  have hc : (0 : ℝ) ≤ (1 + δ / (1 - δ)) / (2 * τ * (1 - κ ^ 2)) := by positivity
  have h0 : ‖(0 : E d)‖ < R / 3 := by simpa using by linarith
  have hlip := htay.lipschitz_sharp hc h0 hw
  -- the graph map at the base point is zero
  have hzero : graphOf (G.tang p) (G.tang (Ψ 0)) = 0 := by
    rw [hΨ0]; exact graphOf_self hPi
  rw [hzero, sub_zero, sub_zero] at hlip
  -- the gap is at most the slope
  have hwR : ‖w‖ < R := by linarith
  have hQi := G.tang_idem (Ψ w) (hΨS w hwR)
  have hQs := G.tang_selfadj (Ψ w) (hΨS w hwR)
  have hgap := norm_proj_sub_le_graphOf hPs hPi hQs hQi (hδv w hwR) hδ1
    (graphOf_spec hPs hPi hQi hδ0 (hδv w hwR) hδ1).1
    (graphOf_spec hPs hPi hQi hδ0 (hδv w hwR) hδ1).2.1
  refine le_trans hgap (le_trans hlip (le_of_eq ?_))
  field_simp

/-! ### The chart map as a concrete parameterisation -/

/-- Points within `ω/2` of a point of `S` lie in the working tube. -/
theorem mem_halfTube_of_norm_lt {p : E d} (hp : p ∈ S) {y : E d} (hy : ‖y‖ < ω / 2) :
    p + y ∈ halfTube S ω := by
  have h : Metric.infDist (p + y) S ≤ dist (p + y) p := Metric.infDist_le_dist_of_mem hp
  have hd : dist (p + y) p = ‖y‖ := by rw [dist_eq_norm]; congr 1; abel
  rw [hd] at h
  exact lt_of_le_of_lt h hy

open Classical in
/-- A tangential preimage under the chart map, chosen once and for all. -/
noncomputable def chartPre (G : ReachFrame S τ ω) (p : E d) (r : ℝ) (w : E d) : E d :=
  if h : ∃ z : E d, G.tang p z = z ∧ ‖z‖ ≤ r ∧ chartMap G p z = w then h.choose else 0

theorem chartPre_spec (G : ReachFrame S τ ω) (p : E d) (r : ℝ) {w : E d}
    (h : ∃ z : E d, G.tang p z = z ∧ ‖z‖ ≤ r ∧ chartMap G p z = w) :
    G.tang p (chartPre G p r w) = chartPre G p r w ∧
      ‖chartPre G p r w‖ ≤ r ∧ chartMap G p (chartPre G p r w) = w := by
  rw [chartPre, dite_eq_left h]
  exact h.choose_spec

/-- The chart parameterisation of `S` over `T_pS`. -/
noncomputable def chartPt (G : ReachFrame S τ ω) (p : E d) (r : ℝ) (v : E d) : E d :=
  G.proj (p + chartPre G p r (G.tang p v))

set_option maxHeartbeats 2000000 in
-- the graph map and its inverse are elaborated together
/-- **The sharp tangent-space variation (R2), from the reach and a crude
variation bound.**  The crude constant `α` only has to make the chart exist;
the *output* constant is `(1 + O(r/τ))/τ`, so iterating the statement once
converges to Federer's sharp `1/τ`. -/
theorem tang_var_sharp (G : ReachFrame S τ ω) {α r δ κ : ℝ}
    (hα : 0 ≤ α) (hr : 0 < r)
    (hvar : ∀ a ∈ S, ∀ b ∈ S, ‖G.tang a - G.tang b‖ ≤ α * ‖a - b‖)
    (hαr : α * r ≤ 1 / 2) (hrω : r + α * r ^ 2 < ω / 2)
    (hδ : α * (r + α * r ^ 2) ≤ δ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hκ : (r + α * r ^ 2) / τ + δ ≤ κ) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hrτ : 2 * (r + α * r ^ 2) < τ)
    {p q : E d} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : ‖q - p‖ < (r - α * r ^ 2) / 3) :
    ‖G.tang p - G.tang q‖ ≤ (1 + δ / (1 - δ)) / (τ * (1 - κ ^ 2)) * ‖q - p‖ := by
  classical
  have hτ : 0 < τ := G.tau_pos
  have hω : 0 < ω := G.om_pos
  have hPs := G.tang_selfadj p hp
  have hPi := G.tang_idem p hp
  have hP1 : ‖G.tang p‖ ≤ 1 := norm_proj_le_one hPs hPi
  set ρ : ℝ := r + α * r ^ 2 with hρdef
  set R : ℝ := r - α * r ^ 2 with hRdef
  have hαr2 : α * r ^ 2 ≤ r / 2 := by nlinarith [hαr, hr.le]
  have hR : 0 < R := by rw [hRdef]; nlinarith
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; positivity
  have hrωs : r < ω / 2 := by rw [hρdef] at hrω; nlinarith [mul_nonneg hα (sq_nonneg r)]
  -- the quadratic escape of a tangent ray, in the form the chart needs
  have hquad : ∀ z : E d, G.tang p z = z → ‖z‖ ≤ r →
      Metric.infDist (p + z) S ≤ α * ‖z‖ ^ 2 := by
    intro z hz hzn
    rcases eq_or_ne z 0 with rfl | hz0
    · simpa using le_of_eq (Metric.infDist_zero_of_mem hp)
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hu1 : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hnz,
        inv_mul_cancel₀ (ne_of_gt hnz)]
    have hut : G.tang p (‖z‖⁻¹ • z) = ‖z‖⁻¹ • z := by rw [map_smul, hz]
    have hseg : ∀ s ∈ Set.Icc (0 : ℝ) ‖z‖, p + s • (‖z‖⁻¹ • z) ∈ halfTube S ω := by
      intro s hs
      refine mem_halfTube_of_norm_lt hp ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hu1, mul_one]
      exact lt_of_le_of_lt (le_trans hs.2 hzn) hrωs
    have hrw : p + ‖z‖ • (‖z‖⁻¹ • z) = p + z := by
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnz), one_smul]
    have := infDist_ray_le G hα hvar hp hut hu1 hnz.le
      (le_trans (mul_le_mul_of_nonneg_left hzn hα) hαr) hseg
    rwa [hrw] at this
  have hquad' : ∀ z : E d, G.tang p z = z → ‖z‖ ≤ r →
      ‖chartMap G p z - z‖ ≤ α * ‖z‖ ^ 2 := by
    intro z hz hzn
    refine norm_chartMap_sub_le G hα hvar hp hz
      (le_trans (mul_le_mul_of_nonneg_left hzn hα) hαr) ?_ ?_
    · intro s hs
      refine mem_halfTube_of_norm_lt hp ?_
      rcases eq_or_ne z 0 with rfl | hz0
      · simpa using by positivity
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hu1 : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hnz,
          inv_mul_cancel₀ (ne_of_gt hnz)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hu1, mul_one]
      exact lt_of_le_of_lt (le_trans hs.2 hzn) hrωs
    · exact mem_halfTube_of_norm_lt hp (lt_of_le_of_lt hzn hrωs)
  -- the chart is onto the ball of radius `R`
  have hsurj : ∀ v : E d, ‖v‖ < R →
      ∃ z : E d, G.tang p z = z ∧ ‖z‖ ≤ r ∧ chartMap G p z = G.tang p v := by
    intro v hv
    refine chartMap_surjOn G hα hvar hp hr hαr hrωs hquad' (hPi v) ?_
    have h1 : ‖G.tang p v‖ ≤ ‖v‖ := by
      have := ContinuousLinearMap.le_opNorm (G.tang p) v
      nlinarith [norm_nonneg v, hP1]
    rw [hRdef] at hv; linarith
  set Ψ : E d → E d := fun v => chartPt G p r v with hΨdef
  -- the five properties of the parameterisation
  have hz : ∀ v : E d, ‖v‖ < R →
      G.tang p (chartPre G p r (G.tang p v)) = chartPre G p r (G.tang p v) ∧
        ‖chartPre G p r (G.tang p v)‖ ≤ r ∧
        chartMap G p (chartPre G p r (G.tang p v)) = G.tang p v :=
    fun v hv => chartPre_spec G p r (hsurj v hv)
  have htube : ∀ v : E d, ‖v‖ < R → p + chartPre G p r (G.tang p v) ∈ halfTube S ω :=
    fun v hv => mem_halfTube_of_norm_lt hp (lt_of_le_of_lt (hz v hv).2.1 hrωs)
  have hΨS : ∀ v : E d, ‖v‖ < R → Ψ v ∈ S :=
    fun v hv => G.proj_mem _ (htube v hv)
  have hΨt : ∀ v : E d, ‖v‖ < R → G.tang p (Ψ v - p) = G.tang p v := by
    intro v hv
    have := (hz v hv).2.2
    rw [chartMap] at this
    exact this
  have hΨρ : ∀ v : E d, ‖v‖ < R → ‖Ψ v - p‖ ≤ ρ := by
    intro v hv
    set zz : E d := chartPre G p r (G.tang p v) with hzz
    have hd : ‖Ψ v - (p + zz)‖ = Metric.infDist (p + zz) S := by
      rw [hΨdef]
      simp only [chartPt, ← hzz]
      rw [← norm_neg]
      have : -(G.proj (p + zz) - (p + zz)) = (p + zz) - G.proj (p + zz) := by abel
      rw [this]
      exact G.proj_dist _ (htube v hv)
    have hq2 : Metric.infDist (p + zz) S ≤ α * ‖zz‖ ^ 2 :=
      hquad zz (hz v hv).1 (hz v hv).2.1
    have hzn : ‖zz‖ ≤ r := (hz v hv).2.1
    have hsq : α * ‖zz‖ ^ 2 ≤ α * r ^ 2 := by
      have : ‖zz‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg zz]
      exact mul_le_mul_of_nonneg_left this hα
    calc ‖Ψ v - p‖ = ‖(Ψ v - (p + zz)) + zz‖ := by congr 1; abel
      _ ≤ ‖Ψ v - (p + zz)‖ + ‖zz‖ := norm_add_le _ _
      _ ≤ α * r ^ 2 + r := by rw [hd]; linarith
      _ = ρ := by rw [hρdef]; ring
  have hδv : ∀ v : E d, ‖v‖ < R → ‖G.tang p - G.tang (Ψ v)‖ ≤ δ := by
    intro v hv
    have h1 := hvar p hp (Ψ v) (hΨS v hv)
    have h2 : ‖p - Ψ v‖ ≤ ρ := by rw [norm_sub_rev]; exact hΨρ v hv
    have := mul_le_mul_of_nonneg_left h2 hα
    linarith [h1, hδ]
  have hΨ0 : Ψ 0 = p := by
    have hv0 : ‖(0 : E d)‖ < R := by simpa using hR
    refine (chart_injective G hα hvar hp hp (hΨS 0 hv0) (by simp) ?_ ?_).symm
    · have h1 : ‖Ψ 0 - p‖ ≤ ρ := hΨρ 0 hv0
      linarith [hrτ]
    · rw [hΨt 0 hv0]; simp
  -- locate `q` in the chart
  set w : E d := G.tang p (q - p) with hwdef
  have hwn : ‖w‖ ≤ ‖q - p‖ := by
    have := ContinuousLinearMap.le_opNorm (G.tang p) (q - p)
    nlinarith [norm_nonneg (q - p), hP1]
  have hwR3 : ‖w‖ < R / 3 := lt_of_le_of_lt hwn (by rw [hRdef]; exact hpq)
  have hwR : ‖w‖ < R := by linarith
  have hΨw : Ψ w = q := by
    refine (chart_injective G hα hvar hp hq (hΨS w hwR) ?_ ?_ ?_).symm
    · nlinarith [hpq, hwn, hR, hαr, hα, norm_nonneg (q - p), hrωs]
    · have h1 : ‖Ψ w - p‖ ≤ ρ := hΨρ w hwR
      have h2 : ‖q - p‖ ≤ ρ := by
        have : ‖q - p‖ < R / 3 := hpq
        nlinarith [hα, sq_nonneg r, hr.le]
      calc ‖Ψ w - q‖ = ‖(Ψ w - p) - (q - p)‖ := by congr 1; abel
        _ ≤ ‖Ψ w - p‖ + ‖q - p‖ := norm_sub_le _ _
        _ < τ := by linarith
    · rw [hΨt w hwR, hwdef]
      exact (hPi (q - p)).symm
  have hmain := chart_tang_var G hp hR hρ0 hΨS hΨt hΨρ hδv hδ0 hδ1 hκ hκ0 hκ1 hΨ0 hwR3
  rw [hΨw] at hmain
  refine le_trans hmain ?_
  have hcpos : (0 : ℝ) ≤ (1 + δ / (1 - δ)) / (τ * (1 - κ ^ 2)) := by
    have : (0 : ℝ) < 1 - δ := by linarith
    have h2 : (0 : ℝ) < 1 - κ ^ 2 := by nlinarith
    positivity
  exact mul_le_mul_of_nonneg_left hwn hcpos

/-! ### Chaining: from a local estimate to the full one

The chart lives inside the working tube, so its radius is capped by `ω`, while
the pairs (R2) is applied to are separated by a fraction of `ω`.  The gap is
closed by chaining along the curve `γ(t) = π(p + t(q-p))`, whose length is
controlled by Federer's projection estimate (R3): the segment stays within
`‖q-p‖/2` of `S`, so `γ` is `τ/(τ - ‖q-p‖/2)`-Lipschitz, and the chained bound
costs only that factor. -/

end Basin
