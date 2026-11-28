import Basin.TangentVariation

/-!
# The maximal angle between two subspaces

Lieutier–Wintraecken state their tangent-variation bound in the **maximal angle**
metric on the Grassmannian,

  `∠(A,B) = max_{a ∈ A} min_{b ∈ B} ∠(a,b)`,

symmetrized, with the Grassmannian carrying `sin ∠` as its metric.  This file
builds that metric in the form the development needs, and proves the one fact
that makes gluing possible: it satisfies the **triangle inequality**.

Working with suprema over unit spheres is painful in Lean and unnecessary, so
the angle is carried as a *predicate*: `AngLe P Q θ` says that no unit vector
fixed by either projector is more than `θ` away from the other's range.  The
triangle inequality then reads `AngLe P Q θ₁ → AngLe Q R θ₂ → AngLe P R (θ₁+θ₂)`,
which is exactly the form the chaining argument consumes.

The two conversions to the operator norm are `norm_sub_le_sin_of_angLe`
(`‖P-Q‖ ≤ sin θ`) and `angLe_of_norm_sub_le` (`‖P-Q‖ ≤ s → AngLe P Q (arcsin s)`).

**Why the angle and not the operator norm.**  Gluing in `‖P-Q‖` is lossy: the
operator norm is the *sine* of the angle, and sines add strictly worse than
angles do.  Chaining `n` steps in the angle and taking the sine once at the end
is what turns the chord–arc bound `d_S ≤ 2τ arcsin(‖p-q‖/2τ)` into the sharp
`‖P_p - P_q‖ ≤ ‖p-q‖/τ`, via `sin(2 arcsin u) = 2u√(1-u²) ≤ 2u`.

The spherical triangle inequality itself is Mathlib's
`InnerProductGeometry.angle_le_angle_add_angle`.
-/

noncomputable section

open scoped Topology NNReal RealInnerProductSpace

open InnerProductGeometry

namespace Basin

variable {d : ℕ}

/-! ## The angle from a vector to the range of an orthogonal projector -/

/-- For a unit vector `u` and an orthogonal projector `P`, the cosine of the
angle from `u` to `P u` is `‖P u‖`.  This also covers `P u = 0`, where both
sides are `0` because Mathlib's `angle u 0` is `π/2`. -/
theorem cos_angle_proj {P : E d →L[ℝ] E d}
    (hs : ∀ u v : E d, ⟪P u, v⟫ = ⟪u, P v⟫) (hi : ∀ u : E d, P (P u) = P u)
    {u : E d} (hu : ‖u‖ = 1) :
    Real.cos (angle u (P u)) = ‖P u‖ := by
  rw [cos_angle, hu, one_mul, ← inner_self_proj hs hi u]
  rcases eq_or_ne (P u) 0 with h0 | h0
  · rw [h0]; simp
  · have hp : 0 < ‖P u‖ := norm_pos_iff.mpr h0
    field_simp

/-- The angle from a unit vector to the range of an orthogonal projector is at
most `π/2`. -/
theorem angle_proj_le_pi_div_two {P : E d →L[ℝ] E d}
    (hs : ∀ u v : E d, ⟪P u, v⟫ = ⟪u, P v⟫) (hi : ∀ u : E d, P (P u) = P u)
    {u : E d} (hu : ‖u‖ = 1) :
    angle u (P u) ≤ Real.pi / 2 := by
  have hcos : Real.cos (angle u (P u)) = ‖P u‖ := cos_angle_proj hs hi hu
  have h : 0 ≤ Real.cos (angle u (P u)) := by rw [hcos]; exact norm_nonneg _
  by_contra hcon
  push Not at hcon
  have hlt : Real.cos (angle u (P u)) < 0 := by
    have h1 : angle u (P u) ≤ Real.pi := angle_le_pi _ _
    exact Real.cos_neg_of_pi_div_two_lt_of_lt hcon (by linarith [Real.pi_pos])
  linarith

/-- **`P u` realizes the angle to the range of `P`.**  For a unit vector `u` and
any `z` fixed by `P`, the angle from `u` to `P u` is at most the angle from `u`
to `z`: the orthogonal projection is the closest direction in the range. -/
theorem angle_proj_le_angle_of_mem {P : E d →L[ℝ] E d}
    (hs : ∀ u v : E d, ⟪P u, v⟫ = ⟪u, P v⟫) (hi : ∀ u : E d, P (P u) = P u)
    {u : E d} (hu : ‖u‖ = 1) {z : E d} (hz : P z = z) :
    angle u (P u) ≤ angle u z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · -- `angle u 0 = π/2`, and the left side never exceeds `π/2`
    rw [angle_zero_right]
    exact angle_proj_le_pi_div_two hs hi hu
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  -- `⟪u, z⟫ = ⟪P u, z⟫ ≤ ‖P u‖‖z‖`
  have hinner : ⟪u, z⟫ = ⟪P u, z⟫ := by
    rw [hs u z, hz]
  have hcs : ⟪P u, z⟫ ≤ ‖P u‖ * ‖z‖ := real_inner_le_norm _ _
  have hcosz : Real.cos (angle u z) ≤ ‖P u‖ := by
    rw [cos_angle, hu, one_mul, hinner, div_le_iff₀ hzn]
    exact hcs
  -- pass back through `arccos`
  have hcosu : Real.cos (angle u (P u)) = ‖P u‖ := cos_angle_proj hs hi hu
  have h1 : Real.arccos (‖P u‖) ≤ Real.arccos (Real.cos (angle u z)) :=
    Real.arccos_le_arccos hcosz
  rwa [← hcosu, Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _),
    Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)] at h1

/-- For a unit vector, the distance to the range of an orthogonal projector is
the sine of the angle. -/
theorem norm_sub_proj_eq_sin {P : E d →L[ℝ] E d}
    (hs : ∀ u v : E d, ⟪P u, v⟫ = ⟪u, P v⟫) (hi : ∀ u : E d, P (P u) = P u)
    {u : E d} (hu : ‖u‖ = 1) :
    ‖u - P u‖ = Real.sin (angle u (P u)) := by
  have hpyth : ‖u‖ ^ 2 = ‖P u‖ ^ 2 + ‖u - P u‖ ^ 2 := pythagorean_proj P hs hi u
  have hcos : Real.cos (angle u (P u)) = ‖P u‖ := cos_angle_proj hs hi hu
  have hsin2 : Real.sin (angle u (P u)) ^ 2 = ‖u - P u‖ ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (angle u (P u))
    rw [hcos] at h
    rw [hu] at hpyth
    nlinarith [hpyth, h]
  have hsnn : 0 ≤ Real.sin (angle u (P u)) := sin_angle_nonneg _ _
  nlinarith [hsin2, hsnn, norm_nonneg (u - P u)]

/-! ## The maximal-angle predicate, and its triangle inequality -/

/-- `AngLe P Q θ`: every unit vector in the range of either projector is within
angle `θ` of the range of the other.  This is
`∠(range P, range Q) ≤ θ` in Lieutier–Wintraecken's maximal-angle metric. -/
def AngLe (P Q : E d →L[ℝ] E d) (θ : ℝ) : Prop :=
  (∀ u : E d, ‖u‖ = 1 → P u = u → angle u (Q u) ≤ θ) ∧
  (∀ v : E d, ‖v‖ = 1 → Q v = v → angle v (P v) ≤ θ)

theorem AngLe.mono {P Q : E d →L[ℝ] E d} {θ θ' : ℝ} (h : AngLe P Q θ)
    (hle : θ ≤ θ') : AngLe P Q θ' :=
  ⟨fun u hu hPu => le_trans (h.1 u hu hPu) hle,
   fun v hv hQv => le_trans (h.2 v hv hQv) hle⟩

/-- The one-sided step of the triangle inequality: if every unit vector of
`range P` is within `θ₁` of `range Q`, and every unit vector of `range Q` is
within `θ₂` of `range R`, then every unit vector of `range P` is within
`θ₁ + θ₂` of `range R`.

The mid vector for the spherical triangle inequality is `Q u`, and the target is
`R (Q u)` — a vector of `range R`, whose angle to `u` dominates the angle from
`u` to `R u` by `angle_proj_le_angle_of_mem`. -/
theorem angLe_trans_aux {P Q R : E d →L[ℝ] E d}
    (_hQs : ∀ u v : E d, ⟪Q u, v⟫ = ⟪u, Q v⟫) (hQi : ∀ u : E d, Q (Q u) = Q u)
    (hRs : ∀ u v : E d, ⟪R u, v⟫ = ⟪u, R v⟫) (hRi : ∀ u : E d, R (R u) = R u)
    {θ₁ θ₂ : ℝ} (hθ₂ : 0 ≤ θ₂)
    (h₁ : ∀ u : E d, ‖u‖ = 1 → P u = u → angle u (Q u) ≤ θ₁)
    (h₂ : ∀ u : E d, ‖u‖ = 1 → Q u = u → angle u (R u) ≤ θ₂)
    {u : E d} (hu : ‖u‖ = 1) (hPu : P u = u) :
    angle u (R u) ≤ θ₁ + θ₂ := by
  have hstep₁ : angle u (Q u) ≤ θ₁ := h₁ u hu hPu
  rcases eq_or_ne (Q u) 0 with h0 | h0
  · -- `u ⟂ range Q`, so `θ₁ ≥ π/2` and the claim is the trivial bound
    rw [h0, angle_zero_right] at hstep₁
    have := angle_proj_le_pi_div_two hRs hRi hu
    linarith
  -- the unit vector of `range Q` in the direction of `Q u`
  have hqn : 0 < ‖Q u‖ := norm_pos_iff.mpr h0
  set v : E d := ‖Q u‖⁻¹ • Q u with hvdef
  have hvnorm : ‖v‖ = 1 := by
    rw [hvdef, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hqn,
      inv_mul_cancel₀ (ne_of_gt hqn)]
  have hQv : Q v = v := by
    rw [hvdef, map_smul, hQi]
  -- `angle (Q u) (R (Q u)) = angle v (R v)` by positive scaling
  have hscale : angle (Q u) (R (Q u)) = angle v (R v) := by
    have hQu : Q u = ‖Q u‖ • v := by
      rw [hvdef, smul_smul, mul_inv_cancel₀ (ne_of_gt hqn), one_smul]
    rw [hQu, map_smul, angle_smul_smul (ne_of_gt hqn)]
  have hstep₂ : angle (Q u) (R (Q u)) ≤ θ₂ := by
    rw [hscale]; exact h₂ v hvnorm hQv
  -- the projection realizes the angle to `range R`
  have hclose : angle u (R u) ≤ angle u (R (Q u)) :=
    angle_proj_le_angle_of_mem hRs hRi hu (hRi (Q u))
  -- spherical triangle inequality with mid vector `Q u`
  have htri : angle u (R (Q u)) ≤ angle u (Q u) + angle (Q u) (R (Q u)) :=
    angle_le_angle_add_angle u (Q u) (R (Q u))
  linarith

/-- **The triangle inequality for the maximal angle.**  This is what lets a
local tangent-variation estimate be glued along a path: the angles add, and the
sine is taken only once, at the end. -/
theorem AngLe.trans {P Q R : E d →L[ℝ] E d}
    (hPs : ∀ u v : E d, ⟪P u, v⟫ = ⟪u, P v⟫) (hPi : ∀ u : E d, P (P u) = P u)
    (hQs : ∀ u v : E d, ⟪Q u, v⟫ = ⟪u, Q v⟫) (hQi : ∀ u : E d, Q (Q u) = Q u)
    (hRs : ∀ u v : E d, ⟪R u, v⟫ = ⟪u, R v⟫) (hRi : ∀ u : E d, R (R u) = R u)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    (h₁ : AngLe P Q θ₁) (h₂ : AngLe Q R θ₂) :
    AngLe P R (θ₁ + θ₂) := by
  constructor
  · intro u hu hPu
    exact angLe_trans_aux hQs hQi hRs hRi hθ₂ h₁.1 h₂.1 hu hPu
  · intro v hv hRv
    have h := angLe_trans_aux hQs hQi hPs hPi hθ₁ h₂.2 h₁.2 hv hRv
    linarith

/-! ## Conversion to the operator norm -/

/-- **From the angle to the operator norm.**  `‖P - Q‖ ≤ sin θ`. -/
theorem norm_sub_le_sin_of_angLe {P Q : E d →L[ℝ] E d}
    (hPs : ∀ u v : E d, ⟪P u, v⟫ = ⟪u, P v⟫) (hPi : ∀ u : E d, P (P u) = P u)
    (hQs : ∀ u v : E d, ⟪Q u, v⟫ = ⟪u, Q v⟫) (hQi : ∀ u : E d, Q (Q u) = Q u)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) (h : AngLe P Q θ) :
    ‖P - Q‖ ≤ Real.sin θ := by
  have hsnn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0
    (by linarith [Real.pi_pos])
  -- the one-sided bound, from the angle bound and monotonicity of `sin`
  have key : ∀ (A B : E d →L[ℝ] E d),
      (∀ u v : E d, ⟪A u, v⟫ = ⟪u, A v⟫) → (∀ u : E d, A (A u) = A u) →
      (∀ u : E d, ‖u‖ = 1 → B u = u → angle u (A u) ≤ θ) →
      ∀ u : E d, B u = u → ‖u - A u‖ ≤ Real.sin θ * ‖u‖ := by
    intro A B hAs hAi hang u hBu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    set w : E d := ‖u‖⁻¹ • u with hwdef
    have hwn : ‖w‖ = 1 := by
      rw [hwdef, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hun,
        inv_mul_cancel₀ (ne_of_gt hun)]
    have hBw : B w = w := by rw [hwdef, map_smul, hBu]
    have hangw : angle w (A w) ≤ θ := hang w hwn hBw
    have heq : ‖w - A w‖ = Real.sin (angle w (A w)) :=
      norm_sub_proj_eq_sin hAs hAi hwn
    have hsin : Real.sin (angle w (A w)) ≤ Real.sin θ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [angle_nonneg w (A w), Real.pi_pos]) hθ hangw
    have hsm : ‖u‖ • (w - A w) = u - A u := by
      rw [smul_sub, ← ContinuousLinearMap.map_smul, hwdef, smul_smul,
        mul_inv_cancel₀ (ne_of_gt hun), one_smul]
    calc ‖u - A u‖ = ‖u‖ * ‖w - A w‖ := by
          rw [← hsm, norm_smul, Real.norm_eq_abs, abs_of_pos hun]
      _ ≤ ‖u‖ * Real.sin θ := by
          rw [heq]
          exact mul_le_mul_of_nonneg_left hsin hun.le
      _ = Real.sin θ * ‖u‖ := mul_comm _ _
  have hA := key P Q hPs hPi h.2
  have hB := key Q P hQs hQi h.1
  have hmax := norm_proj_sub_le_max hPs hPi hQs hQi hsnn hsnn hA hB
  rwa [max_self] at hmax

/-- **From the operator norm to the angle.**  `‖P - Q‖ ≤ s` gives the angle
bound `arcsin s`. -/
theorem angLe_of_norm_sub_le {P Q : E d →L[ℝ] E d}
    (hPs : ∀ u v : E d, ⟪P u, v⟫ = ⟪u, P v⟫) (hPi : ∀ u : E d, P (P u) = P u)
    (hQs : ∀ u v : E d, ⟪Q u, v⟫ = ⟪u, Q v⟫) (hQi : ∀ u : E d, Q (Q u) = Q u)
    {s : ℝ} (_hs1 : s ≤ 1) (h : ‖P - Q‖ ≤ s) :
    AngLe P Q (Real.arcsin s) := by
  -- a unit vector whose distance to the other range is at most `s` is within
  -- angle `arcsin s` of it
  have key : ∀ A : E d →L[ℝ] E d,
      (∀ u v : E d, ⟪A u, v⟫ = ⟪u, A v⟫) → (∀ u : E d, A (A u) = A u) →
      ∀ u : E d, ‖u‖ = 1 → ‖u - A u‖ ≤ s → angle u (A u) ≤ Real.arcsin s := by
    intro A hAs hAi u hu hnorm
    have heq : ‖u - A u‖ = Real.sin (angle u (A u)) :=
      norm_sub_proj_eq_sin hAs hAi hu
    have hangle : angle u (A u) ≤ Real.pi / 2 :=
      angle_proj_le_pi_div_two hAs hAi hu
    have hsin : Real.sin (angle u (A u)) ≤ s := heq ▸ hnorm
    have h1 : Real.arcsin (Real.sin (angle u (A u))) ≤ Real.arcsin s :=
      Real.arcsin_le_arcsin hsin
    rwa [Real.arcsin_sin (by linarith [angle_nonneg u (A u), Real.pi_pos])
      hangle] at h1
  -- on a unit vector, `‖(P - Q) u‖ ≤ ‖P - Q‖ ≤ s`
  have hop : ∀ w : E d, ‖w‖ = 1 → ‖(P - Q) w‖ ≤ s := by
    intro w hw
    calc ‖(P - Q) w‖ ≤ ‖P - Q‖ * ‖w‖ := (P - Q).le_opNorm w
      _ = ‖P - Q‖ := by rw [hw, mul_one]
      _ ≤ s := h
  constructor
  · intro u hu hPu
    refine key Q hQs hQi u hu ?_
    have hrw : u - Q u = (P - Q) u := by
      rw [sub_apply, hPu]
    rw [hrw]
    exact hop u hu
  · intro v hv hQv
    refine key P hPs hPi v hv ?_
    have hrw : v - P v = -((P - Q) v) := by
      rw [sub_apply, hQv]; abel
    rw [hrw, norm_neg]
    exact hop v hv

end Basin

end
