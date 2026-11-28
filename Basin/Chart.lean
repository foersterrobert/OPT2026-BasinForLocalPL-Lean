import Basin.TangentVariation
import Basin.AEMeanValue
import Basin.Brouwer.brouwer

/-!
# Nearby tangent spaces are graphs

Step one of the sharp form of (R2).  If `P` and `Q` are orthogonal projections
with `‖P - Q‖ ≤ δ < 1`, then `ran Q` is the *graph* of a linear map
`A : ran P → ker P`, with `‖A‖ ≤ δ/(1-δ)`.

Everything is phrased with operators on `E d`; no subspace types appear.  The
map is built from the Neumann inverse of

`C := P Q P + (1 - P)`,     `1 - C = P (P - Q) P`,     `‖1 - C‖ ≤ δ`,

by `A := (1 - P) Q C⁻¹ P`.
-/

-- the graph-map construction inverts a Neumann series in an operator algebra,
-- and every declaration below needs the raised budget; the per-declaration form
-- would repeat the same `set_option` a dozen times
set_option linter.style.setOption false
set_option maxHeartbeats 1000000

noncomputable section

open scoped RealInnerProductSpace

namespace Basin

variable {d : ℕ}

/-- An orthogonal projection has norm at most one. -/
theorem norm_proj_le_one {P : E d →L[ℝ] E d}
    (hs : ∀ u v : E d, ⟪P u, v⟫ = ⟪u, P v⟫) (hi : ∀ u : E d, P (P u) = P u) :
    ‖P‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  rcases eq_or_ne (P v) 0 with h0 | h0
  · rw [h0, norm_zero]; exact norm_nonneg v
  have hpos : 0 < ‖P v‖ := norm_pos_iff.mpr h0
  have hkey : ‖P v‖ ^ 2 ≤ ‖v‖ * ‖P v‖ := by
    rw [inner_self_proj hs hi v]
    exact real_inner_le_norm _ _
  nlinarith

/-- `1 - P` is also a projection of norm at most one. -/
theorem norm_one_sub_proj_le_one {P : E d →L[ℝ] E d}
    (hs : ∀ u v : E d, ⟪P u, v⟫ = ⟪u, P v⟫) (hi : ∀ u : E d, P (P u) = P u) :
    ‖(1 : E d →L[ℝ] E d) - P‖ ≤ 1 := by
  have hs' : ∀ u v : E d, ⟪(1 - P) u, v⟫ = ⟪u, (1 - P) v⟫ := by
    intro u v
    simp only [sub_apply, one_apply_eq_self,
      inner_sub_left, inner_sub_right, hs u v]
  have hi' : ∀ u : E d, (1 - P) ((1 - P) u) = (1 - P) u := by
    intro u
    simp only [sub_apply, one_apply_eq_self, map_sub, hi]
    abel
  exact norm_proj_le_one hs' hi'

/-! ## The graph map -/

/-- **The graph map of `ran Q` over `ran P`.**  A *total* definition: the
Neumann inverse is taken with `Ring.inverse`, which returns `0` off the units,
so `graphOf` is available as a derivative field without carrying its
hypotheses.  Under `‖P - Q‖ < 1` it is the honest graph map
(`graphOf_spec`). -/
def graphOf (P Q : E d →L[ℝ] E d) : E d →L[ℝ] E d :=
  (1 - P) * Q * Ring.inverse (P * Q * P + (1 - P)) * P

/-- `graphOf` factors through `P`: it is determined by the tangential part. -/
theorem graphOf_proj {P Q : E d →L[ℝ] E d} (hPi : ∀ u : E d, P (P u) = P u) (v : E d) :
    graphOf P Q (P v) = graphOf P Q v := by
  simp only [graphOf, mul_apply_eq_comp, hPi]

/-- **A tangent space near `ran P` is a graph over it.**  With `‖P - Q‖ ≤ δ < 1`
the map `graphOf P Q` satisfies `P (A v) = 0`, `v + A v ∈ ran Q` for every
`v ∈ ran P`, and `‖A‖ ≤ δ/(1-δ)`. -/
theorem graphOf_spec {P Q : E d →L[ℝ] E d}
    (hPs : ∀ u v : E d, ⟪P u, v⟫ = ⟪u, P v⟫) (hPi : ∀ u : E d, P (P u) = P u)
    (hQi : ∀ u : E d, Q (Q u) = Q u)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ‖P - Q‖ ≤ δ) (hδ1 : δ < 1) :
      (∀ v : E d, P v = v → Q (v + graphOf P Q v) = v + graphOf P Q v) ∧
      (∀ v : E d, P (graphOf P Q v) = 0) ∧
      ‖graphOf P Q‖ ≤ δ / (1 - δ) := by
  classical
  have hP1 : ‖P‖ ≤ 1 := norm_proj_le_one hPs hPi
  have hP1' : ‖(1 : E d →L[ℝ] E d) - P‖ ≤ 1 := norm_one_sub_proj_le_one hPs hPi
  set C : E d →L[ℝ] E d := P * Q * P + (1 - P) with hC
  -- `1 - C = P (P - Q) P`
  have hsub : (1 : E d →L[ℝ] E d) - C = P * (P - Q) * P := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [hC, sub_apply, add_apply,
      one_apply_eq_self, mul_apply_eq_comp, map_sub, hPi]
    abel
  have hnorm : ‖(1 : E d →L[ℝ] E d) - C‖ ≤ δ := by
    rw [hsub]
    have h1 : ‖P * (P - Q) * P‖ ≤ ‖P * (P - Q)‖ * ‖P‖ := norm_mul_le _ _
    have h2 : ‖P * (P - Q)‖ ≤ ‖P‖ * ‖P - Q‖ := norm_mul_le _ _
    have h3 : (0 : ℝ) ≤ ‖P - Q‖ := norm_nonneg _
    have h4 : (0 : ℝ) ≤ ‖P‖ := norm_nonneg _
    have h5 : ‖P * (P - Q)‖ ≤ 1 * δ := le_trans h2 (by nlinarith)
    nlinarith [mul_nonneg (norm_nonneg (P * (P - Q))) h4]
  have hlt : ‖(1 : E d →L[ℝ] E d) - C‖ < 1 := lt_of_le_of_lt hnorm hδ1
  set u : (E d →L[ℝ] E d)ˣ := Units.oneSub ((1 : E d →L[ℝ] E d) - C) hlt with hu
  have huval : (u : E d →L[ℝ] E d) = C := by rw [hu, Units.val_oneSub]; abel
  have hmul : (u : E d →L[ℝ] E d) * (↑u⁻¹ : E d →L[ℝ] E d) = 1 := u.mul_inv
  have h1d : (0 : ℝ) < 1 - δ := by linarith
  -- the Neumann bound `‖C⁻¹‖ ≤ (1-δ)⁻¹`
  have hinvnorm : ‖(↑u⁻¹ : E d →L[ℝ] E d)‖ ≤ (1 - δ)⁻¹ := by
    have hid : (↑u⁻¹ : E d →L[ℝ] E d) = 1 + ((1 : E d →L[ℝ] E d) - C) * ↑u⁻¹ := by
      have he : ((1:E d →L[ℝ] E d) - C) * ↑u⁻¹ = ↑u⁻¹ - C * ↑u⁻¹ := by
        rw [sub_mul, one_mul]
      rw [he, ← huval, hmul]; abel
    have hb : ‖(↑u⁻¹ : E d →L[ℝ] E d)‖ ≤ 1 + δ * ‖(↑u⁻¹ : E d →L[ℝ] E d)‖ := by
      conv_lhs => rw [hid]
      refine le_trans (norm_add_le _ _) ?_
      have h2 : ‖((1 : E d →L[ℝ] E d) - C) * ↑u⁻¹‖ ≤ δ * ‖(↑u⁻¹ : E d →L[ℝ] E d)‖ :=
        le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
      have h1 : ‖(1 : E d →L[ℝ] E d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      linarith
    have key : ‖(↑u⁻¹ : E d →L[ℝ] E d)‖ * (1 - δ) ≤ 1 := by nlinarith
    calc ‖(↑u⁻¹ : E d →L[ℝ] E d)‖
        = ‖(↑u⁻¹ : E d →L[ℝ] E d)‖ * (1 - δ) / (1 - δ) := by field_simp
      _ ≤ 1 / (1 - δ) := by gcongr
      _ = (1 - δ)⁻¹ := one_div _
  -- the graph map
  have hgo : graphOf P Q = (1 - P) * Q * (↑u⁻¹ : E d →L[ℝ] E d) * P := by
    rw [graphOf, ← hC, ← huval, Ring.inverse_unit]
  rw [hgo]
  refine ⟨?_, ?_, ?_⟩
  · -- `v + A v ∈ ran Q` for `v ∈ ran P`
    intro v hv
    set w : E d := (↑u⁻¹ : E d →L[ℝ] E d) v with hw
    have hCw : C w = v := by
      have hap := congrArg (fun M : E d →L[ℝ] E d => M v) hmul
      simp only [mul_apply_eq_comp, one_apply_eq_self] at hap
      rw [hw, ← huval]
      exact hap
    have hCw' : P (Q (P w)) + (w - P w) = v := by
      have h := hCw
      simp only [hC, add_apply, mul_apply_eq_comp,
        sub_apply, one_apply_eq_self] at h
      exact h
    have hPw : P w = w := by
      have happ : P (P (Q (P w)) + (w - P w)) = P v := by rw [hCw']
      rw [map_add, map_sub, hPi, hPi, sub_self, add_zero, hv] at happ
      have h := hCw'
      rw [happ] at h
      exact (sub_eq_zero.mp (left_eq_add.mp h.symm)).symm
    have hvQ : v = P (Q w) := by
      have := hCw
      simp only [hC, add_apply, mul_apply_eq_comp,
        sub_apply, one_apply_eq_self, hPw] at this
      rw [← this]; abel
    have hAv : ((1 - P) * Q * (↑u⁻¹ : E d →L[ℝ] E d) * P) v = Q w - P (Q w) := by
      simp only [mul_apply_eq_comp, sub_apply,
        one_apply_eq_self, hv, ← hw]
    rw [hAv]
    have hsum : v + (Q w - P (Q w)) = Q w := by rw [hvQ]; abel
    rw [hsum, hQi]
  · intro v
    simp [hPi]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    set w : E d := (↑u⁻¹ : E d →L[ℝ] E d) (P v) with hw
    have hCw : C w = P v := by
      have hap := congrArg (fun M : E d →L[ℝ] E d => M (P v)) hmul
      simp only [mul_apply_eq_comp, one_apply_eq_self] at hap
      rw [hw, ← huval]; exact hap
    have hCw' : P (Q (P w)) + (w - P w) = P v := by
      have h := hCw
      simp only [hC, add_apply, mul_apply_eq_comp,
        sub_apply, one_apply_eq_self] at h
      exact h
    have hPw : P w = w := by
      have happ : P (P (Q (P w)) + (w - P w)) = P (P v) := by rw [hCw']
      rw [map_add, map_sub, hPi, hPi, sub_self, add_zero, hPi] at happ
      have h := hCw'
      rw [happ] at h
      exact (sub_eq_zero.mp (left_eq_add.mp h.symm)).symm
    have hval : ((1 - P) * Q * (↑u⁻¹ : E d →L[ℝ] E d) * P) v = (1 - P) ((Q - P) w) := by
      simp only [mul_apply_eq_comp, sub_apply,
        one_apply_eq_self, ← hw, map_sub, hPw]
      abel
    rw [hval]
    have hb1 : ‖(1 - P) ((Q - P) w)‖ ≤ ‖(1 : E d →L[ℝ] E d) - P‖ * ‖(Q - P) w‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hb2 : ‖(Q - P) w‖ ≤ ‖Q - P‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    have hb3 : ‖Q - P‖ ≤ δ := by rwa [norm_sub_rev]
    have hb4 : ‖w‖ ≤ (1 - δ)⁻¹ * ‖v‖ := by
      have h1 : ‖w‖ ≤ ‖(↑u⁻¹ : E d →L[ℝ] E d)‖ * ‖P v‖ :=
        (hw ▸ ContinuousLinearMap.le_opNorm _ _)
      have h2 : ‖P v‖ ≤ ‖v‖ := by
        have := ContinuousLinearMap.le_opNorm P v
        nlinarith [norm_nonneg v, hP1]
      nlinarith [norm_nonneg (↑u⁻¹ : E d →L[ℝ] E d), norm_nonneg (P v), hinvnorm,
        norm_nonneg v]
    have hnn : (0 : ℝ) ≤ ‖w‖ := norm_nonneg _
    have : δ / (1 - δ) * ‖v‖ = δ * ((1 - δ)⁻¹ * ‖v‖) := by field_simp
    rw [this]
    nlinarith [hb1, hb2, hb3, hb4, hP1', norm_nonneg ((Q - P) w), norm_nonneg v]

/-- The graph of a subspace over itself is flat. -/
theorem graphOf_self {P : E d →L[ℝ] E d} (hPi : ∀ u : E d, P (P u) = P u) :
    graphOf P P = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [graphOf, mul_apply_eq_comp, sub_apply,
    one_apply_eq_self, zero_apply, hPi, sub_self]

/-- **Every element of `ran Q` lies on the graph.**  The converse inclusion to
`graphOf_spec`: `‖P - Q‖ < 1` rules out a nonzero vector of `ran Q` killed
by `P`. -/
theorem mem_graphOf {P Q : E d →L[ℝ] E d}
    (hPi : ∀ u : E d, P (P u) = P u)
    {δ : ℝ} (hδ : ‖P - Q‖ ≤ δ) (hδ1 : δ < 1)
    (hA1 : ∀ v : E d, P v = v → Q (v + graphOf P Q v) = v + graphOf P Q v)
    (hA2 : ∀ v : E d, P (graphOf P Q v) = 0)
    {x : E d} (hx : Q x = x) : x = P x + graphOf P Q (P x) := by
  have hv : P (P x) = P x := hPi x
  have hQv := hA1 (P x) hv
  set n : E d := x - (P x + graphOf P Q (P x)) with hn
  have hQn : Q n = n := by rw [hn, map_sub, hx, hQv]
  have hPn : P n = 0 := by
    rw [hn, map_sub, map_add, hv, hA2, add_zero, sub_self]
  have hid : n = (Q - P) n := by
    simp only [sub_apply, hQn, hPn, sub_zero]
  have hnorm : ‖n‖ ≤ δ * ‖n‖ := by
    have h1 : ‖(Q - P) n‖ ≤ ‖Q - P‖ * ‖n‖ := ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖Q - P‖ ≤ δ := by rwa [norm_sub_rev]
    calc ‖n‖ = ‖(Q - P) n‖ := by rw [← hid]
      _ ≤ ‖Q - P‖ * ‖n‖ := h1
      _ ≤ δ * ‖n‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hz : n = 0 := by
    by_contra hne
    have := norm_pos_iff.mpr hne
    nlinarith
  rw [hn] at hz
  exact (sub_eq_zero.mp hz)

/-- **The gap between a subspace and a graph over it is at most the slope.**
Both halves of `norm_proj_sub_le_max` are bounded by `‖A‖`, so there is no
factor `2`: this is what makes the chart estimate sharp. -/
theorem norm_proj_sub_le_graphOf {P Q : E d →L[ℝ] E d}
    (hPs : ∀ u v : E d, ⟪P u, v⟫ = ⟪u, P v⟫) (hPi : ∀ u : E d, P (P u) = P u)
    (hQs : ∀ u v : E d, ⟪Q u, v⟫ = ⟪u, Q v⟫) (hQi : ∀ u : E d, Q (Q u) = Q u)
    {δ : ℝ} (hδ : ‖P - Q‖ ≤ δ) (hδ1 : δ < 1)
    (hA1 : ∀ v : E d, P v = v → Q (v + graphOf P Q v) = v + graphOf P Q v)
    (hA2 : ∀ v : E d, P (graphOf P Q v) = 0) :
    ‖P - Q‖ ≤ ‖graphOf P Q‖ := by
  have hP1 : ‖P‖ ≤ 1 := norm_proj_le_one hPs hPi
  have hQ1 : ‖(1 : E d →L[ℝ] E d) - Q‖ ≤ 1 := norm_one_sub_proj_le_one hQs hQi
  rw [← max_self ‖graphOf P Q‖]
  refine norm_proj_sub_le_max hPs hPi hQs hQi
    (norm_nonneg (graphOf P Q)) (norm_nonneg (graphOf P Q)) ?_ ?_
  · -- a vector of `ran Q` is `P u + A (P u)`, so its normal part is `A (P u)`
    intro u hu
    have h := mem_graphOf hPi hδ hδ1 hA1 hA2 hu
    have hrw : u - P u = graphOf P Q (P u) := sub_eq_of_eq_add' h
    rw [hrw]
    have h1 : ‖graphOf P Q (P u)‖ ≤ ‖graphOf P Q‖ * ‖P u‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖P u‖ ≤ ‖u‖ := by
      have := ContinuousLinearMap.le_opNorm P u
      nlinarith [norm_nonneg u, hP1]
    nlinarith [norm_nonneg (graphOf P Q), h1, h2]
  · -- a vector of `ran P` differs from its `Q`-projection by `(1-Q)(A v)`
    intro v hv
    have h := hA1 v hv
    have h2 : Q v + Q (graphOf P Q v) = v + graphOf P Q v := by rw [← map_add]; exact h
    have h3 : v - Q v - (Q (graphOf P Q v) - graphOf P Q v)
        = (v + graphOf P Q v) - (Q v + Q (graphOf P Q v)) := by abel
    have h4 : v - Q v - (Q (graphOf P Q v) - graphOf P Q v) = 0 := by
      rw [h3, ← h2, sub_self]
    have hvq : v - Q v = Q (graphOf P Q v) - graphOf P Q v := sub_eq_zero.mp h4
    have hneg : Q (graphOf P Q v) - graphOf P Q v
        = -((1 - Q) (graphOf P Q v)) := by
      simp only [sub_apply, one_apply_eq_self]
      abel
    rw [hvq, hneg, norm_neg]
    have h5 : ‖(1 - Q) (graphOf P Q v)‖
        ≤ ‖(1 : E d →L[ℝ] E d) - Q‖ * ‖graphOf P Q v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h6 : ‖graphOf P Q v‖ ≤ ‖graphOf P Q‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    nlinarith [norm_nonneg (graphOf P Q v), norm_nonneg v, norm_nonneg (graphOf P Q),
      h5, h6, hQ1]

/-! ## The tangent ray leaves `S` only quadratically

For a unit tangent `u` at `p ∈ S`, `dist(p + t u, S) ≤ α t²`, where `α` is any
Lipschitz constant for the tangent-projector field (the Davis–Kahan constant
`L_H/μ` will do).  The proof is a Dini comparison.  Writing
`φ(t) = dist(p + t u, S)` and `e(t)` for the normal residual,

* `φ(z)² ≤ φ(x)² + 2(z-x)⟪e(x),u⟫ + (z-x)²`   (the nearest point at `x` is a
  competitor at `z`), and
* `⟪e(x),u⟫ ≤ α(x + φ(x))·φ(x)`               (`u` is tangent at `p`, `e(x)` is
  normal at `π(p+xu)`, and the two projectors differ by `α‖p - π(p+xu)‖`),

so the upper right Dini derivative of `φ` is at most `α(x + φ(x))`.  Comparison
against `B(t) = αt² + εt + ε/(2α+1)` — whose positive constant term forces every
touching point to have `φ > 0`, which is exactly where the Dini bound is
available — and `ε ↓ 0` give the claim. -/

section Ray

variable {S : Set (E d)} {τ ω : ℝ}

/-- `t ↦ dist(p + t u, S)` is `1`-Lipschitz when `‖u‖ = 1`. -/
theorem lipschitz_infDist_ray {p u : E d} (hu1 : ‖u‖ = 1) (x z : ℝ) :
    |Metric.infDist (p + z • u) S - Metric.infDist (p + x • u) S| ≤ |z - x| := by
  have hd : dist (p + z • u) (p + x • u) = |z - x| := by
    rw [dist_eq_norm, show p + z • u - (p + x • u) = (z - x) • u by module,
      norm_smul, hu1, mul_one, Real.norm_eq_abs]
  have h1 := Metric.infDist_le_infDist_add_dist (x := p + z • u) (y := p + x • u) (s := S)
  have h2 := Metric.infDist_le_infDist_add_dist (x := p + x • u) (y := p + z • u) (s := S)
  rw [hd] at h1
  rw [dist_comm, hd] at h2
  rw [abs_le]
  constructor <;> linarith

/-- The competitor inequality: the nearest point at `x` bounds the distance at `z`. -/
theorem infDist_ray_sq_le (G : ReachFrame S τ ω) {p u : E d} (hu1 : ‖u‖ = 1)
    {x : ℝ} (hx : p + x • u ∈ halfTube S ω) (z : ℝ) :
    Metric.infDist (p + z • u) S ^ 2
      ≤ Metric.infDist (p + x • u) S ^ 2
        + 2 * (z - x) * ⟪G.nres (p + x • u), u⟫ + (z - x) ^ 2 := by
  have hmem : G.proj (p + x • u) ∈ S := G.proj_mem _ hx
  have hle : Metric.infDist (p + z • u) S ≤ ‖(p + z • u) - G.proj (p + x • u)‖ := by
    have := Metric.infDist_le_dist_of_mem (x := p + z • u) hmem
    rwa [dist_eq_norm] at this
  have hrw : (p + z • u) - G.proj (p + x • u) = G.nres (p + x • u) + (z - x) • u := by
    simp only [ReachFrame.nres]; module
  have hsq : ‖G.nres (p + x • u) + (z - x) • u‖ ^ 2
      = ‖G.nres (p + x • u)‖ ^ 2 + 2 * (z - x) * ⟪G.nres (p + x • u), u⟫
        + (z - x) ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hu1, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have hd : ‖G.nres (p + x • u)‖ = Metric.infDist (p + x • u) S := G.norm_nres_eq _ hx
  rw [hrw] at hle
  have hnn : (0 : ℝ) ≤ Metric.infDist (p + z • u) S := Metric.infDist_nonneg
  calc Metric.infDist (p + z • u) S ^ 2
      ≤ ‖G.nres (p + x • u) + (z - x) • u‖ ^ 2 := by
        nlinarith [hle, hnn, norm_nonneg (G.nres (p + x • u) + (z - x) • u)]
    _ = ‖G.nres (p + x • u)‖ ^ 2 + 2 * (z - x) * ⟪G.nres (p + x • u), u⟫
          + (z - x) ^ 2 := hsq
    _ = Metric.infDist (p + x • u) S ^ 2 + 2 * (z - x) * ⟪G.nres (p + x • u), u⟫
          + (z - x) ^ 2 := by rw [hd]

/-- The inner product `⟪e(x), u⟫` is controlled by the tangent variation. -/
theorem inner_nres_ray_le (G : ReachFrame S τ ω) {α : ℝ} (hα : 0 ≤ α)
    (hvar : ∀ q ∈ S, ∀ q' ∈ S, ‖G.tang q - G.tang q'‖ ≤ α * ‖q - q'‖)
    {p u : E d} (hp : p ∈ S) (hu : G.tang p u = u) (hu1 : ‖u‖ = 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : p + x • u ∈ halfTube S ω) :
    ⟪G.nres (p + x • u), u⟫
      ≤ α * (x + Metric.infDist (p + x • u) S) * Metric.infDist (p + x • u) S := by
  set y : E d := G.proj (p + x • u) with hy
  have hyS : y ∈ S := G.proj_mem _ hx
  have hnres : G.tang y (G.nres (p + x • u)) = 0 := G.tang_normal _ hx
  have hstep : ⟪G.nres (p + x • u), u⟫
      = ⟪(G.tang p - G.tang y) (G.nres (p + x • u)), u⟫ := by
    have h1 : ⟪G.nres (p + x • u), u⟫ = ⟪G.nres (p + x • u), G.tang p u⟫ := by rw [hu]
    rw [h1, ← G.tang_selfadj p hp]
    simp only [sub_apply, hnres, sub_zero]
  rw [hstep]
  have hb1 : ⟪(G.tang p - G.tang y) (G.nres (p + x • u)), u⟫
      ≤ ‖(G.tang p - G.tang y) (G.nres (p + x • u))‖ * ‖u‖ := real_inner_le_norm _ _
  have hb2 : ‖(G.tang p - G.tang y) (G.nres (p + x • u))‖
      ≤ ‖G.tang p - G.tang y‖ * ‖G.nres (p + x • u)‖ := ContinuousLinearMap.le_opNorm _ _
  have hb3 : ‖G.tang p - G.tang y‖ ≤ α * ‖p - y‖ := hvar p hp y hyS
  have hb4 : ‖p - y‖ ≤ x + Metric.infDist (p + x • u) S := by
    have he : p - y = -(x • u) + G.nres (p + x • u) := by
      simp only [ReachFrame.nres, hy]; module
    rw [he]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_neg, norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_nonneg hx0,
      G.norm_nres_eq _ hx]
  have hd : ‖G.nres (p + x • u)‖ = Metric.infDist (p + x • u) S := G.norm_nres_eq _ hx
  have hnn : (0 : ℝ) ≤ Metric.infDist (p + x • u) S := Metric.infDist_nonneg
  rw [hu1, mul_one] at hb1
  have hvnn : (0 : ℝ) ≤ ‖G.tang p - G.tang y‖ := norm_nonneg _
  calc ⟪(G.tang p - G.tang y) (G.nres (p + x • u)), u⟫
      ≤ ‖(G.tang p - G.tang y) (G.nres (p + x • u))‖ := hb1
    _ ≤ ‖G.tang p - G.tang y‖ * ‖G.nres (p + x • u)‖ := hb2
    _ = ‖G.tang p - G.tang y‖ * Metric.infDist (p + x • u) S := by rw [hd]
    _ ≤ (α * ‖p - y‖) * Metric.infDist (p + x • u) S := by
        exact mul_le_mul_of_nonneg_right hb3 hnn
    _ ≤ (α * (x + Metric.infDist (p + x • u) S)) * Metric.infDist (p + x • u) S := by
        refine mul_le_mul_of_nonneg_right ?_ hnn
        exact mul_le_mul_of_nonneg_left hb4 hα

/-- The slope bound at a point where the distance is positive. -/
theorem slope_infDist_ray_lt (G : ReachFrame S τ ω) {α : ℝ} (hα : 0 ≤ α)
    (hvar : ∀ q ∈ S, ∀ q' ∈ S, ‖G.tang q - G.tang q'‖ ≤ α * ‖q - q'‖)
    {p u : E d} (hp : p ∈ S) (hu : G.tang p u = u) (hu1 : ‖u‖ = 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : p + x • u ∈ halfTube S ω)
    (hposx : 0 < Metric.infDist (p + x • u) S)
    {r : ℝ} (hr : α * (x + Metric.infDist (p + x • u) S) < r) :
    ∀ᶠ z in nhdsWithin x (Set.Ioi x),
      slope (fun s => Metric.infDist (p + s • u) S) x z < r := by
  set φ : ℝ → ℝ := fun s => Metric.infDist (p + s • u) S with hφ
  set ip : ℝ := ⟪G.nres (p + x • u), u⟫ with hip
  have hiple : ip ≤ α * (x + φ x) * φ x := inner_nres_ray_le G hα hvar hp hu hu1 hx0 hx
  have hrpos : 0 < r := lt_of_le_of_lt (by positivity) hr
  set c : ℝ := 2 * φ x * r - 2 * ip with hc
  have hcpos : 0 < c := by
    have h1 : α * (x + φ x) * φ x < r * φ x := by
      exact (mul_lt_mul_of_pos_right hr hposx)
    rw [hc]; nlinarith [hiple, h1]
  filter_upwards [Ioo_mem_nhdsGT_of_mem (Set.mem_Ico.mpr
    ⟨le_refl x, lt_add_of_pos_right x hcpos⟩)] with z hz
  obtain ⟨hz1, hz2⟩ := Set.mem_Ioo.mp hz
  have hzx : 0 < z - x := by linarith
  by_contra hcon
  push Not at hcon
  have hslope : r * (z - x) ≤ φ z - φ x := by
    rw [slope_def_field, le_div_iff₀ hzx] at hcon
    linarith [hcon]
  have hsq := infDist_ray_sq_le G hu1 hx z
  have hφxnn : 0 ≤ φ x := Metric.infDist_nonneg
  have hφznn : 0 ≤ φ z := Metric.infDist_nonneg
  have hApos : (0 : ℝ) ≤ r * (z - x) := mul_nonneg hrpos.le hzx.le
  have hlow : φ x ^ 2 + 2 * φ x * (r * (z - x)) + (r * (z - x)) ^ 2 ≤ φ z ^ 2 := by
    have h1 : (0 : ℝ) ≤ φ z - φ x - r * (z - x) := by linarith
    have h2 : (0 : ℝ) ≤ φ z + φ x + r * (z - x) := by linarith
    nlinarith [mul_nonneg h1 h2]
  have hkey : 2 * φ x * r + r ^ 2 * (z - x) ≤ 2 * ip + (z - x) := by
    nlinarith [hlow, hsq, hzx]
  nlinarith [hkey, hz2, hzx, mul_nonneg hzx.le (sq_nonneg r)]

/-- **The tangent ray leaves `S` quadratically.** -/
theorem infDist_ray_le (G : ReachFrame S τ ω) {α : ℝ} (hα : 0 ≤ α)
    (hvar : ∀ q ∈ S, ∀ q' ∈ S, ‖G.tang q - G.tang q'‖ ≤ α * ‖q - q'‖)
    {p u : E d} (hp : p ∈ S) (hu : G.tang p u = u) (hu1 : ‖u‖ = 1)
    {T : ℝ} (hT0 : 0 ≤ T) (hαT : α * T ≤ 1 / 2)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) T, p + s • u ∈ halfTube S ω) :
    Metric.infDist (p + T • u) S ≤ α * T ^ 2 := by
  set φ : ℝ → ℝ := fun s => Metric.infDist (p + s • u) S with hφ
  have hφ0 : φ 0 = 0 := by
    simp only [hφ, zero_smul, add_zero]
    exact Metric.infDist_zero_of_mem hp
  have hcont : ContinuousOn φ (Set.Icc 0 T) := by
    refine (LipschitzWith.continuous (K := 1) ?_).continuousOn
    refine LipschitzWith.of_dist_le_mul fun z x => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact lipschitz_infDist_ray hu1 x z
  -- the Dini majorant
  set f' : ℝ → ℝ := fun x => if 0 < φ x then α * (x + φ x) else 1 with hf'
  have hslopes : ∀ x ∈ Set.Ico (0 : ℝ) T, ∀ r, f' x < r →
      ∃ᶠ z in nhdsWithin x (Set.Ioi x), slope φ x z < r := by
    intro x hx r hrx
    have hx0 : (0 : ℝ) ≤ x := hx.1
    have hxmem : p + x • u ∈ halfTube S ω := hseg x ⟨hx.1, le_of_lt hx.2⟩
    by_cases hp0 : 0 < φ x
    · rw [hf'] at hrx; simp only [ite_eq_left hp0] at hrx
      exact (slope_infDist_ray_lt G hα hvar hp hu hu1 hx0 hxmem hp0 hrx).frequently
    · rw [hf'] at hrx; simp only [ite_eq_right hp0] at hrx
      have hz : φ x = 0 := le_antisymm (not_lt.mp hp0) Metric.infDist_nonneg
      refine Filter.Eventually.frequently ?_
      filter_upwards [self_mem_nhdsWithin] with z hzmem
      have hzx : 0 < z - x := sub_pos.mpr hzmem
      have hb : |φ z - φ x| ≤ |z - x| := lipschitz_infDist_ray (p := p) hu1 x z
      have h1 : φ z ≤ |z - x| := by
        rw [hz, sub_zero] at hb
        exact le_trans (le_abs_self _) hb
      rw [slope_def_field, div_lt_iff₀ hzx, hz, sub_zero]
      rw [abs_of_pos hzx] at h1
      nlinarith [h1, hzx, hrx]
  -- comparison against `α t² + ε t + ε/(2α+1)`, for every `ε > 0`
  have hmain : ∀ ε > (0 : ℝ), φ T ≤ α * T ^ 2 + ε * T + ε / (2 * α + 1) := by
    intro ε hε
    set B : ℝ → ℝ := fun t => α * t ^ 2 + ε * t + ε / (2 * α + 1) with hB
    set B' : ℝ → ℝ := fun t => 2 * α * t + ε with hB'
    have hBd : ∀ t, HasDerivAt B (B' t) t := by
      intro t
      have h1 : HasDerivAt (fun y : ℝ => α * y ^ 2) (α * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul α
      have h2 : HasDerivAt (fun y : ℝ => ε * y) ε t := by
        simpa using (hasDerivAt_id t).const_mul ε
      have h3 := (h1.add h2).add_const (ε / (2 * α + 1))
      have hval : α * (2 * t) + ε = B' t := by rw [hB']; ring
      rw [hB, ← hval]
      exact h3
    have hden : (0 : ℝ) < 2 * α + 1 := by linarith
    have hstart : φ 0 ≤ B 0 := by
      rw [hφ0, hB]; positivity
    have hbound : ∀ x ∈ Set.Ico (0 : ℝ) T, φ x = B x → f' x < B' x := by
      intro x hx heq
      have hx0 : (0 : ℝ) ≤ x := hx.1
      have hpos : 0 < φ x := by
        rw [heq, hB]
        have hd0 : (0 : ℝ) < ε / (2 * α + 1) := by positivity
        nlinarith [mul_nonneg hα (sq_nonneg x), mul_nonneg hε.le hx0, hd0]
      have hval : f' x = α * (x + φ x) := by rw [hf']; simp only [ite_eq_left hpos]
      rw [hval, heq]
      simp only [hB, hB']
      have hax : α * x ≤ 1 / 2 := by nlinarith [hα, hx0, hx.2, hαT]
      have haxnn : (0 : ℝ) ≤ α * x := mul_nonneg hα hx0
      have h1 : α * (α * x ^ 2) ≤ (1/2) * (α * x) := by nlinarith [haxnn, hax]
      have h2 : α * (ε * x) ≤ ε / 2 := by
        have hm := mul_le_mul_of_nonneg_right hax hε.le
        nlinarith [hm]
      have h3 : α * (ε / (2 * α + 1)) < ε / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
        nlinarith [hε, hα]
      nlinarith [h1, h2, h3, haxnn, hε]
    have := image_le_of_liminf_slope_right_lt_deriv_boundary hcont hslopes hstart hBd hbound
      (Set.right_mem_Icc.mpr hT0)
    simpa [hB] using this
  -- let `ε ↓ 0`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hden : (0 : ℝ) < 2 * α + 1 := by linarith
  set ε' : ℝ := ε / (T + 1 + 1) with hε'
  have hε'pos : 0 < ε' := by rw [hε']; positivity
  have := hmain ε' hε'pos
  have hb1 : ε' * T ≤ ε' * T := le_refl _
  have hb2 : ε' / (2 * α + 1) ≤ ε' := by
    rw [div_le_iff₀ hden]; nlinarith [hε'pos.le, hα]
  have hsum : ε' * T + ε' ≤ ε := by
    rw [hε']
    rw [div_mul_eq_mul_div, ← add_div, div_le_iff₀ (by positivity : (0 : ℝ) < T + 1 + 1)]
    nlinarith [hT0, hε.le]
  linarith

end Ray

/-! ## The chart map

`chartMap G p z := P_p (π(p+z) - p)` is the tangential component of the nearest
point to `p + z`.  It is a perturbation of the identity of size `α‖z‖²` on the
tangent space, so Brouwer makes it surjective onto a slightly smaller ball —
which is what says `S` is a *graph* over `T_pS` near `p`. -/

section ChartMap

variable {S : Set (E d)} {τ ω : ℝ}

/-- The tangential component of the nearest-point map, based at `p`. -/
def chartMap (G : ReachFrame S τ ω) (p z : E d) : E d :=
  G.tang p (G.proj (p + z) - p)

/-- `chartMap` moves points by at most `α‖z‖²`: it is a quadratic perturbation
of the identity on `T_pS`. -/
theorem norm_chartMap_sub_le (G : ReachFrame S τ ω) {α : ℝ} (hα : 0 ≤ α)
    (hvar : ∀ q ∈ S, ∀ q' ∈ S, ‖G.tang q - G.tang q'‖ ≤ α * ‖q - q'‖)
    {p : E d} (hp : p ∈ S) {z : E d} (hz : G.tang p z = z)
    (hαz : α * ‖z‖ ≤ 1 / 2)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) ‖z‖,
      p + s • (‖z‖⁻¹ • z) ∈ halfTube S ω)
    (hmem : p + z ∈ halfTube S ω) :
    ‖chartMap G p z - z‖ ≤ α * ‖z‖ ^ 2 := by
  have hPle : ‖G.tang p‖ ≤ 1 :=
    norm_proj_le_one (G.tang_selfadj p hp) (G.tang_idem p hp)
  -- the distance bound at `p + z`
  have hdist : Metric.infDist (p + z) S ≤ α * ‖z‖ ^ 2 := by
    rcases eq_or_ne z 0 with rfl | hz0
    · simpa using le_of_eq (Metric.infDist_zero_of_mem hp)
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hu1 : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hnz,
        inv_mul_cancel₀ (ne_of_gt hnz)]
    have hut : G.tang p (‖z‖⁻¹ • z) = ‖z‖⁻¹ • z := by rw [map_smul, hz]
    have hrw : p + ‖z‖ • (‖z‖⁻¹ • z) = p + z := by
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnz), one_smul]
    have := infDist_ray_le G hα hvar hp hut hu1 (le_of_lt hnz) hαz hseg
    rwa [hrw] at this
  -- the tangential error is at most the distance
  have hrw2 : chartMap G p z - z = -(G.tang p (G.nres (p + z))) := by
    have h1 : G.nres (p + z) = (p + z) - G.proj (p + z) := rfl
    simp only [chartMap, h1, map_sub]
    have : G.tang p (p + z) = G.tang p p + z := by rw [map_add, hz]
    rw [map_add]
    abel_nf
    rw [hz]
    abel
  rw [hrw2, norm_neg]
  have hb : ‖G.tang p (G.nres (p + z))‖ ≤ ‖G.nres (p + z)‖ := by
    have := ContinuousLinearMap.le_opNorm (G.tang p) (G.nres (p + z))
    nlinarith [norm_nonneg (G.nres (p + z)), hPle]
  rw [G.norm_nres_eq _ hmem] at hb
  linarith

/-- The tangent slice `{z ∈ T_pS : ‖z‖ ≤ r}` is compact, convex and nonempty. -/
theorem tangentBall_props (G : ReachFrame S τ ω) (p : E d) {r : ℝ} (hr : 0 ≤ r) :
    Convex ℝ {z : E d | G.tang p z = z ∧ ‖z‖ ≤ r} ∧
    IsCompact {z : E d | G.tang p z = z ∧ ‖z‖ ≤ r} ∧
    Set.Nonempty {z : E d | G.tang p z = z ∧ ‖z‖ ≤ r} := by
  have hset : {z : E d | G.tang p z = z ∧ ‖z‖ ≤ r}
      = {z : E d | G.tang p z = z} ∩ Metric.closedBall 0 r := by
    ext z; simp [Metric.mem_closedBall, dist_zero_right, Set.mem_inter_iff]
  have hconvlin : Convex ℝ {z : E d | G.tang p z = z} := by
    intro z₁ h₁ z₂ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rw [map_add, map_smul, map_smul, h₁, h₂]
  refine ⟨?_, ?_, ⟨0, by simp [hr]⟩⟩
  · rw [hset]
    exact hconvlin.inter (convex_closedBall 0 r)
  · rw [hset]
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine IsClosed.inter ?_ Metric.isClosed_closedBall
      have : {z : E d | G.tang p z = z} = (fun z => G.tang p z - z) ⁻¹' {0} := by
        ext z; simp [sub_eq_zero]
      rw [this]
      exact IsClosed.preimage (by fun_prop) isClosed_singleton
    · exact (Metric.isBounded_closedBall).subset Set.inter_subset_right

set_option maxHeartbeats 1000000 in
-- Brouwer is applied to a self-map of the tangent slice
/-- **The chart is onto a slightly smaller ball.**  Brouwer's fixed-point
theorem applied to `ψ(z) := z - chartMap(z) + w`, which maps the tangent slice
into itself because `chartMap` moves points only quadratically. -/
theorem chartMap_surjOn (G : ReachFrame S τ ω) {α : ℝ} (hα : 0 ≤ α)
    (_hvar : ∀ q ∈ S, ∀ q' ∈ S, ‖G.tang q - G.tang q'‖ ≤ α * ‖q - q'‖)
    {p : E d} (hp : p ∈ S) {r : ℝ} (hr : 0 < r) (_hαr : α * r ≤ 1 / 2)
    (hrω : r < ω / 2)
    (hquad : ∀ z : E d, G.tang p z = z → ‖z‖ ≤ r → ‖chartMap G p z - z‖ ≤ α * ‖z‖ ^ 2)
    {w : E d} (hw : G.tang p w = w) (hwn : ‖w‖ ≤ r - α * r ^ 2) :
    ∃ z : E d, G.tang p z = z ∧ ‖z‖ ≤ r ∧ chartMap G p z = w := by
  classical
  set K : Set (E d) := {z : E d | G.tang p z = z ∧ ‖z‖ ≤ r} with hK
  obtain ⟨hconv, hcomp, hne⟩ := tangentBall_props G p hr.le
  -- the points of `K` sit in the tube, so `proj` is Lipschitz there
  have htube : ∀ z ∈ K, p + z ∈ halfTube S ω := by
    intro z hz
    have h1 : Metric.infDist (p + z) S ≤ ‖z‖ := by
      have := Metric.infDist_le_dist_of_mem (x := p + z) hp
      rwa [dist_eq_norm, add_sub_cancel_left] at this
    have : Metric.infDist (p + z) S < ω / 2 := lt_of_le_of_lt (le_trans h1 hz.2) hrω
    exact this
  have hlip : ∀ z ∈ K, ∀ z' ∈ K,
      ‖G.proj (p + z) - G.proj (p + z')‖ ≤ (τ / (τ - r)) * ‖z - z'‖ := by
    intro z hz z' hz'
    have hd : ∀ y ∈ K, Metric.infDist (p + y) S ≤ r := by
      intro y hy
      have := Metric.infDist_le_dist_of_mem (x := p + y) hp
      rw [dist_eq_norm, add_sub_cancel_left] at this
      exact le_trans this hy.2
    have h := G.proj_lip_on r hr.le (by linarith [G.om_le]) _ (hd z hz) _ (hd z' hz')
    rwa [show p + z - (p + z') = z - z' by abel] at h
  -- the self-map
  have hmaps : ∀ z ∈ K, z - chartMap G p z + w ∈ K := by
    intro z hz
    constructor
    · have h1 : G.tang p (chartMap G p z) = chartMap G p z := by
        simp only [chartMap]; exact G.tang_idem p hp _
      simp only [map_add, map_sub, hz.1, h1, hw]
    · have h1 : ‖z - chartMap G p z‖ ≤ α * ‖z‖ ^ 2 := by
        rw [← norm_neg]
        simpa using hquad z hz.1 hz.2
      have h2 : α * ‖z‖ ^ 2 ≤ α * r ^ 2 := by
        have hzr : ‖z‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg z, hz.2]
        exact mul_le_mul_of_nonneg_left hzr hα
      calc ‖z - chartMap G p z + w‖ ≤ ‖z - chartMap G p z‖ + ‖w‖ := norm_add_le _ _
        _ ≤ α * r ^ 2 + (r - α * r ^ 2) := by linarith
        _ = r := by ring
  have hτr : (0 : ℝ) < τ - r := by
    have h1 := G.tau_pos; have h2 := G.om_le; linarith
  have hcont : Continuous fun z : K => (⟨z.1 - chartMap G p z.1 + w, hmaps z.1 z.2⟩ : K) := by
    refine Continuous.subtype_mk ?_ _
    have hcp : Continuous fun z : K => G.proj (p + z.1) := by
      refine LipschitzWith.continuous
        (K := Real.toNNReal (τ / (τ - r))) (LipschitzWith.of_dist_le_mul fun z z' => ?_)
      rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      refine le_trans (hlip z.1 z.2 z'.1 z'.2) ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hcm : Continuous fun z : K => chartMap G p z.1 := by
      simp only [chartMap]
      exact (G.tang p).continuous.comp (hcp.sub continuous_const)
    exact ((continuous_subtype_val.sub hcm).add continuous_const)
  obtain ⟨z, hz⟩ := brouwer_fixed_point K hconv hcomp hne ⟨_, hcont⟩
  refine ⟨z.1, z.2.1, z.2.2, ?_⟩
  have hval := congrArg Subtype.val hz
  simp only [ContinuousMap.coe_mk] at hval
  have h2 : z.1 - chartMap G p z.1 + w = z.1 := hval
  have h4 : w - chartMap G p z.1 = 0 := by
    have h3 : z.1 - chartMap G p z.1 + w - z.1 = 0 := by rw [h2]; abel
    linear_combination (norm := abel) h3
  exact (sub_eq_zero.mp h4).symm

/-- **Injectivity.**  Two nearby points of `S` with the same tangential
component coincide: the normal difference is killed by its own projector up to
`(R1)`, and by `P_p` up to the tangent variation. -/
theorem chart_injective (G : ReachFrame S τ ω) {α : ℝ} (_hα : 0 ≤ α)
    (hvar : ∀ q ∈ S, ∀ q' ∈ S, ‖G.tang q - G.tang q'‖ ≤ α * ‖q - q'‖)
    {p : E d} (hp : p ∈ S) {y₁ y₂ : E d} (h₁ : y₁ ∈ S) (h₂ : y₂ ∈ S)
    (hα₁ : α * ‖y₁ - p‖ ≤ 1 / 2) (hclose : ‖y₂ - y₁‖ < τ)
    (heq : G.tang p (y₁ - p) = G.tang p (y₂ - p)) : y₁ = y₂ := by
  set n : E d := y₂ - y₁ with hn
  have hPn : G.tang p n = 0 := by
    have : G.tang p n = G.tang p (y₂ - p) - G.tang p (y₁ - p) := by
      rw [hn, ← map_sub]; congr 1; abel
    rw [this, ← heq, sub_self]
  -- (R1) at `y₁`
  have hF1 : ‖n - G.tang y₁ n‖ ≤ ‖n‖ ^ 2 / (2 * τ) := G.chord_normal y₁ h₁ y₂ h₂
  -- the tangent variation controls `G.tang y₁ n`
  have hvarn : ‖G.tang y₁ n‖ ≤ α * ‖y₁ - p‖ * ‖n‖ := by
    have h1 : G.tang y₁ n = (G.tang y₁ - G.tang p) n := by
      simp only [sub_apply, hPn, sub_zero]
    rw [h1]
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact hvar y₁ h₁ p hp
  have hnn : (0 : ℝ) ≤ ‖n‖ := norm_nonneg _
  have hτ : 0 < τ := G.tau_pos
  have hsplit : ‖n‖ ≤ ‖n - G.tang y₁ n‖ + ‖G.tang y₁ n‖ := by
    calc ‖n‖ = ‖(n - G.tang y₁ n) + G.tang y₁ n‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hkey : ‖n‖ * (1 / 2) ≤ ‖n‖ ^ 2 / (2 * τ) := by
    have h1 : α * ‖y₁ - p‖ * ‖n‖ ≤ (1/2) * ‖n‖ :=
      mul_le_mul_of_nonneg_right hα₁ hnn
    linarith [hsplit, hF1, hvarn, h1]
  have hzero : ‖n‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖n‖ := lt_of_le_of_ne hnn (Ne.symm hne)
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * τ)] at hkey
    nlinarith [hkey, hpos, hclose]
  have hn0 : n = 0 := norm_eq_zero.mp hzero
  rw [hn] at hn0
  exact (sub_eq_zero.mp hn0).symm

end ChartMap

end Basin
