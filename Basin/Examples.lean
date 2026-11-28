/-
Copyright (c) 2026 the authors of the accompanying paper. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The authors of the accompanying paper
-/
import Basin.FromReach

/-!
# A non-vacuity witness for `Basin.basin_theorem`

Theorem 1 is instantiated here on a *curved* minimizer manifold: the
objective `f(x) = (‖x‖² - 1)²/4` on `E 2`, whose minimizer set is the unit
circle `S`.  Every hypothesis holds at

`τ₀ = 1`, `d₀ = 1/2`, `μ = 1/2`, `L = 6`, `L_H = 9`, hence `κ = 12`:

* **(A1)** `reach(S) ≥ 1` — in fact `= 1`, since every point of `S` is nearest
  to the centre: on `{|‖x‖-1| < 1}` the nearest point is `x/‖x‖`, unique by the
  equality case of Cauchy–Schwarz;
* **(A2)** `‖∇f(x)‖² = (‖x‖²-1)²‖x‖² ≥ (‖x‖²-1)²/4 = 2·(1/2)·(f(x) - f⋆)` on the
  tube, where `‖x‖ > 1/2`;
* **(A3)** `∇f(x) = (‖x‖²-1)x` is `6`-Lipschitz on the tube (`5.75` suffices);
* **(A4)** `∇²f(x) = (‖x‖²-1)I + 2xxᵀ` is `9`-Lipschitz there.

Unlike a point or an affine `S`, this instance exercises the geometry the
theorem is about: `T_pS = ker ∇²f(p) = p^⊥` is one-dimensional and *turns* with
`p`, and each of the three reach estimates is attained on it — (R1) with
equality, `‖P_p^⊥(q-p)‖ = 1 - ⟪p,q⟫ = ‖q-p‖²/2`; (R3) with equality on each
inner sphere, where `π = x/‖x‖` has Lipschitz constant exactly `1/‖x‖`; and (R2)
asymptotically, which is the sense in which circles force its constant `1`.  The
reach entry `τ₀/14500` of the radius (3) is the binding one, at the true reach
of `S`.

`Basin.Examples.basin_example` is the conclusion of `Basin.basin_theorem` read
off at these values; its entry condition is met by every point of `S` itself.
Its only role is to witness that the hypothesis set of the main theorem is
satisfiable.
-/

noncomputable section

open scoped NNReal RealInnerProductSpace

namespace Basin.Examples

/-- The model objective `f(x) = (‖x‖² - 1)²/4`. -/
def fSph : E 2 → ℝ := fun x => (‖x‖ ^ 2 - 1) ^ 2 / 4

/-- Its minimizer set, the unit circle. -/
def SSph : Set (E 2) := Metric.sphere 0 1

/-- Its Hessian field, `H(x) = (‖x‖²-1)·I + 2·x xᵀ`. -/
def HSph (x : E 2) : E 2 →L[ℝ] E 2 :=
  (‖x‖ ^ 2 - 1) • ContinuousLinearMap.id ℝ (E 2) +
    ContinuousLinearMap.smulRight ((2 : ℝ) • innerSL ℝ x) x

/-- The momentum `a = 1/√(2κ) = 1/√24` at `κ = 12`. -/
def aSph : ℝ := 1 / Real.sqrt 24

/-- The momentum parameter `ρ = (1-a)/(1+a)`. -/
def rhoSph : ℝ := (1 - aSph) / (1 + aSph)

theorem mem_SSph {x : E 2} : x ∈ SSph ↔ ‖x‖ = 1 := by
  simp [SSph]

theorem SSph_nonempty : SSph.Nonempty :=
  ⟨EuclideanSpace.single 0 1, by simp [mem_SSph, PiLp.norm_single]⟩

/-- The radial projection realizes the distance to the circle. -/
theorem dist_proj {x : E 2} (hx : 0 < ‖x‖) : dist x (‖x‖⁻¹ • x) = |‖x‖ - 1| := by
  have hsub : x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x := by
    rw [sub_smul, one_smul]
  have h1 : |1 - ‖x‖⁻¹| * ‖x‖ = |(1 - ‖x‖⁻¹) * ‖x‖| := by
    rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
  have h2 : (1 - ‖x‖⁻¹) * ‖x‖ = ‖x‖ - 1 := by
    field_simp
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, h1, h2]

/-- `dist(x, S) = |‖x‖ - 1|`. -/
theorem infDist_SSph (x : E 2) : Metric.infDist x SSph = |‖x‖ - 1| := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne x 0 with rfl | hx
    · obtain ⟨e, he⟩ := SSph_nonempty
      have h := Metric.infDist_le_dist_of_mem (x := (0 : E 2)) he
      rw [dist_zero_left, mem_SSph.mp he] at h
      simpa using h
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmem : ‖x‖⁻¹ • x ∈ SSph := by
        rw [mem_SSph, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
          inv_mul_cancel₀ hxpos.ne']
      have h := Metric.infDist_le_dist_of_mem (x := x) hmem
      rwa [dist_proj hxpos] at h
  · rw [Metric.le_infDist SSph_nonempty]
    intro y hy
    rw [dist_eq_norm, ← mem_SSph.mp hy]
    exact abs_norm_sub_norm_le x y

theorem mem_tube_iff {r : ℝ} {x : E 2} :
    x ∈ openMetricTube SSph r ↔ |‖x‖ - 1| < r := by
  simp [openMetricTube, infDist_SSph]

/-- **(A1)**: the unit circle has reach at least `1` — indeed exactly `1`. -/
theorem reach_SSph : HasReachAtLeast SSph 1 := by
  refine ⟨one_pos, fun x hx => ?_⟩
  rw [infDist_SSph] at hx
  have hxpos : 0 < ‖x‖ := by
    rcases abs_lt.mp hx with ⟨h1, -⟩; linarith
  have hmem : ‖x‖⁻¹ • x ∈ SSph := by
    rw [mem_SSph, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
      inv_mul_cancel₀ hxpos.ne']
  refine ⟨‖x‖⁻¹ • x, ⟨hmem, ?_⟩, ?_⟩
  · rw [dist_proj hxpos, infDist_SSph]
  · rintro q ⟨hq, hdq⟩
    have hq1 : ‖q‖ = 1 := mem_SSph.mp hq
    rw [infDist_SSph, dist_eq_norm] at hdq
    have hsq : ‖x - q‖ ^ 2 = (‖x‖ - 1) ^ 2 := by rw [hdq, sq_abs]
    rw [norm_sub_sq_real, hq1] at hsq
    have hinner : ⟪x, q⟫ = ‖x‖ * ‖q‖ := by rw [hq1]; nlinarith [hsq]
    have hxq := inner_eq_norm_mul_iff_real.mp hinner
    rw [hq1, one_smul] at hxq
    have hgoal : ‖x‖⁻¹ • x = q := by
      have hc := congrArg (fun v : E 2 => ‖x‖⁻¹ • v) hxq
      simpa [smul_smul, inv_mul_cancel₀ hxpos.ne'] using hc
    exact hgoal.symm

/-- `∇f(x) = (‖x‖² - 1)·x`. -/
theorem hasGradientAt_fSph (x : E 2) :
    HasGradientAt fSph ((‖x‖ ^ 2 - 1) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq : HasFDerivAt (fun y : E 2 => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hq : HasDerivAt (fun t : ℝ => (t - 1) ^ 2 / 4) ((‖x‖ ^ 2 - 1) / 2) (‖x‖ ^ 2) := by
    have h := (((hasDerivAt_id (‖x‖ ^ 2)).sub_const 1).pow 2).div_const 4
    convert h using 1
    · simp
    · simp only [id_eq]
      ring
  have hcomp := hq.comp_hasFDerivAt x hsq
  have hcoeff : ((‖x‖ ^ 2 - 1) / 2) • (2 • innerSL ℝ x) =
      InnerProductSpace.toDual ℝ (E 2) ((‖x‖ ^ 2 - 1) • x) := by
    ext y
    simp
    ring
  rw [← hcoeff]
  exact hcomp

theorem gradient_fSph : gradient fSph = fun x : E 2 => (‖x‖ ^ 2 - 1) • x :=
  funext fun x => (hasGradientAt_fSph x).gradient

theorem fSph_nonneg (x : E 2) : 0 ≤ fSph x := by
  simp only [fSph]
  positivity

/-- `f⋆ = 0`. -/
theorem fStar_fSph : fStar fSph = 0 := by
  have hb : BddBelow (Set.range fSph) := ⟨0, by rintro _ ⟨y, rfl⟩; exact fSph_nonneg y⟩
  obtain ⟨e, he⟩ := SSph_nonempty
  have he0 : fSph e = 0 := by simp [fSph, mem_SSph.mp he]
  refine le_antisymm ?_ (le_ciInf fun y => fSph_nonneg y)
  have h := ciInf_le hb e
  rwa [he0] at h

/-- `S = argmin f`. -/
theorem SSph_eq : SSph = argminSet fSph := by
  ext x
  simp only [argminSet, Set.mem_ofPred_eq]
  constructor
  · intro hx y
    have hx0 : fSph x = 0 := by simp [fSph, mem_SSph.mp hx]
    rw [hx0]
    exact fSph_nonneg y
  · intro hx
    obtain ⟨e, he⟩ := SSph_nonempty
    have h0 : fSph x ≤ 0 := by
      have h := hx e
      rwa [show fSph e = 0 by simp [fSph, mem_SSph.mp he]] at h
    have hx0 : fSph x = 0 := le_antisymm h0 (fSph_nonneg x)
    have hfac : (‖x‖ - 1) * (‖x‖ + 1) = 0 := by
      have : (‖x‖ ^ 2 - 1) ^ 2 = 0 := by
        have := hx0
        simp only [fSph] at this
        nlinarith [this]
      nlinarith [this]
    rw [mem_SSph]
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · nlinarith [norm_nonneg x]

/-- The Hessian field, applied. -/
theorem HSph_apply (x y : E 2) :
    HSph x y = (‖x‖ ^ 2 - 1) • y + (2 * ⟪x, y⟫) • x := by
  simp [HSph]

/-- `∇²f = H`. -/
theorem hasFDerivAt_gradient (x : E 2) :
    HasFDerivAt (gradient fSph) (HSph x) x := by
  rw [gradient_fSph]
  have hc : HasFDerivAt (fun y : E 2 => ‖y‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub_const 1
  have hH : (‖x‖ ^ 2 - 1) • ContinuousLinearMap.id ℝ (E 2) +
      (2 • innerSL ℝ x).smulRight x = HSph x := by
    ext y
    simp [HSph, two_smul]
  rw [← hH]
  exact hc.smul (hasFDerivAt_id x)

/-- `|‖x‖² - ‖z‖²| ≤ 3‖x - z‖` on the tube. -/
theorem abs_norm_sq_sub {x z : E 2} (hx : ‖x‖ ≤ 3 / 2) (hz : ‖z‖ ≤ 3 / 2) :
    |‖x‖ ^ 2 - ‖z‖ ^ 2| ≤ 3 * ‖x - z‖ := by
  have h1 : |‖x‖ - ‖z‖| ≤ ‖x - z‖ := abs_norm_sub_norm_le x z
  have h2 : ‖x‖ ^ 2 - ‖z‖ ^ 2 = (‖x‖ - ‖z‖) * (‖x‖ + ‖z‖) := by ring
  rw [h2, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖x‖ + ‖z‖)]
  nlinarith [abs_nonneg (‖x‖ - ‖z‖), norm_nonneg (x - z)]

/-- **(A4)**: the Hessian field is `9`-Lipschitz on the tube. -/
theorem HSph_lip {x z : E 2} (hx : ‖x‖ ≤ 3 / 2) (hz : ‖z‖ ≤ 3 / 2) :
    ‖HSph x - HSph z‖ ≤ 9 * ‖x - z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have happ : (HSph x - HSph z) y
      = (‖x‖ ^ 2 - ‖z‖ ^ 2) • y + ((2 * ⟪x - z, y⟫) • x + (2 * ⟪z, y⟫) • (x - z)) := by
    simp only [sub_apply, HSph_apply, inner_sub_left]
    module
  have hy : (0:ℝ) ≤ ‖y‖ := norm_nonneg y
  have hxz : (0:ℝ) ≤ ‖x - z‖ := norm_nonneg _
  have b1 : ‖(‖x‖ ^ 2 - ‖z‖ ^ 2) • y‖ ≤ 3 * ‖x - z‖ * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_norm_sq_sub hx hz) hy
  have b2 : ‖(2 * ⟪x - z, y⟫) • x‖ ≤ 3 * ‖x - z‖ * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    have := abs_real_inner_le_norm (x - z) y
    nlinarith [abs_nonneg (⟪x - z, y⟫), norm_nonneg x, mul_nonneg hxz hy]
  have b3 : ‖(2 * ⟪z, y⟫) • (x - z)‖ ≤ 3 * ‖x - z‖ * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    have := abs_real_inner_le_norm z y
    nlinarith [abs_nonneg (⟪z, y⟫), norm_nonneg z, mul_nonneg hxz hy]
  calc ‖(HSph x - HSph z) y‖
      = ‖(‖x‖ ^ 2 - ‖z‖ ^ 2) • y + ((2 * ⟪x - z, y⟫) • x + (2 * ⟪z, y⟫) • (x - z))‖ := by
        rw [happ]
    _ ≤ ‖(‖x‖ ^ 2 - ‖z‖ ^ 2) • y‖
          + (‖(2 * ⟪x - z, y⟫) • x‖ + ‖(2 * ⟪z, y⟫) • (x - z)‖) :=
        le_trans (norm_add_le _ _) (by gcongr; exact norm_add_le _ _)
    _ ≤ 9 * ‖x - z‖ * ‖y‖ := by linarith

theorem norm_lt_of_mem_tube {x : E 2} (hx : x ∈ openMetricTube SSph (1 / 2)) :
    1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 2 := by
  have h := mem_tube_iff.mp hx
  rcases abs_lt.mp h with ⟨h1, h2⟩
  constructor <;> linarith

/-- **(A3)**: `∇f` is `6`-Lipschitz on the tube. -/
theorem grad_lip : LipschitzOnWith 6 (gradient fSph) (openMetricTube SSph (1 / 2)) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  obtain ⟨hx1, hx2⟩ := norm_lt_of_mem_tube hx
  obtain ⟨hy1, hy2⟩ := norm_lt_of_mem_tube hy
  have hgx : gradient fSph x = (‖x‖ ^ 2 - 1) • x := by rw [gradient_fSph]
  have hgy : gradient fSph y = (‖y‖ ^ 2 - 1) • y := by rw [gradient_fSph]
  rw [dist_eq_norm, dist_eq_norm, hgx, hgy]
  have hdec : (‖x‖ ^ 2 - 1) • x - (‖y‖ ^ 2 - 1) • y
      = (‖x‖ ^ 2 - 1) • (x - y) + (‖x‖ ^ 2 - ‖y‖ ^ 2) • y := by module
  have hu : |‖x‖ ^ 2 - 1| ≤ 5 / 4 := by
    rw [abs_le]; constructor <;> nlinarith [norm_nonneg x]
  have b1 : ‖(‖x‖ ^ 2 - 1) • (x - y)‖ ≤ 5 / 4 * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  have b2 : ‖(‖x‖ ^ 2 - ‖y‖ ^ 2) • y‖ ≤ 3 * ‖x - y‖ * (3 / 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := abs_norm_sq_sub (x := x) (z := y) (by linarith) (by linarith)
    nlinarith [abs_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 2), norm_nonneg y, norm_nonneg (x - y)]
  have : ‖(‖x‖ ^ 2 - 1) • x - (‖y‖ ^ 2 - 1) • y‖ ≤ 5 / 4 * ‖x - y‖ + 3 * ‖x - y‖ * (3 / 2) := by
    rw [hdec]
    exact le_trans (norm_add_le _ _) (by linarith)
  have hcoe : ((6 : ℝ≥0) : ℝ) = 6 := by norm_num
  rw [hcoe]
  linarith [norm_nonneg (x - y)]

/-- **(A2)**: `f` is `(1/2)`-PL on the tube. -/
theorem PL_fSph : ∀ x ∈ openMetricTube SSph (1 / 2),
    2 * (1 / 2 : ℝ) * (fSph x - fStar fSph) ≤ ‖gradient fSph x‖ ^ 2 := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := norm_lt_of_mem_tube hx
  rw [fStar_fSph, gradient_fSph]
  have hnorm : ‖(‖x‖ ^ 2 - 1) • x‖ ^ 2 = (‖x‖ ^ 2 - 1) ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [fSph, hnorm]
  nlinarith [sq_nonneg (‖x‖ ^ 2 - 1), norm_nonneg x,
    mul_nonneg (sq_nonneg (‖x‖ ^ 2 - 1)) (by nlinarith [norm_nonneg x] : (0:ℝ) ≤ ‖x‖ ^ 2 - 1 / 4)]

/-- **Theorem 1, instantiated.**  For `f(x) = (‖x‖²-1)²/4` on `E 2`,
whose minimizer set is the unit circle, at `τ₀ = 1`, `d₀ = 1/2`, `μ = 1/2`,
`L = 6`, `L_H = 9` and `κ = 12`: every start within `1/58000` of the circle
stays in the half-width tube and the value decays at the accelerated rate. -/
theorem basin_example (x₀ : E 2) (hx₀ : |‖x₀‖ - 1| ≤ 1 / 58000) (n : ℕ) :
    |‖(nesterovSeqGen fSph (1 / 6) rhoSph (⟨x₀, 0⟩ : NesterovState 2) n).x‖ - 1| < 1 / 2 ∧
    |‖look fSph (1 / 6) rhoSph (⟨x₀, 0⟩ : NesterovState 2) n‖ - 1| < 1 / 2 ∧
    (‖(nesterovSeqGen fSph (1 / 6) rhoSph (⟨x₀, 0⟩ : NesterovState 2) n).x‖ ^ 2 - 1) ^ 2 / 4
      ≤ 2 * Real.exp (-(n : ℝ) / (3 * Real.sqrt 12)) * ((‖x₀‖ ^ 2 - 1) ^ 2 / 4) := by
  have hs0 : 0 < Real.sqrt 12 := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 12 ≤ 4 := by
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
    rw [← h16]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hmain :=
    basin_theorem (S := SSph) (f := fSph) (H := HSph)
      (L := (6 : ℝ≥0)) (μ := 1 / 2) (LH := 9) (τ₀ := 1) (d₀ := 1 / 2) (κ := 12)
      (η := 1 / 6) (a := aSph) (ρ := rhoSph) (x₀ := x₀)
      SSph_eq (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
      reach_SSph PL_fSph
      (fun x _ => (hasGradientAt_fSph x).differentiableAt.differentiableWithinAt)
      grad_lip
      (fun x _ => hasFDerivAt_gradient x)
      (by
        intro x hx z hz
        obtain ⟨-, hx2⟩ := norm_lt_of_mem_tube hx
        obtain ⟨-, hz2⟩ := norm_lt_of_mem_tube hz
        exact HSph_lip (by linarith) (by linarith))
      (by norm_num) (by norm_num [aSph]) rfl
      (by
        rw [infDist_SSph]
        have hmin : min (1 / 2 / 42 : ℝ) (min (1 / 2 / (84*9)) (1 / 14500)) = 1 / 14500 := by
          norm_num
        rw [hmin, le_div_iff₀ hs0]
        nlinarith [abs_nonneg (‖x₀‖ - 1)])
  obtain ⟨h1, h2, h3⟩ := hmain n
  refine ⟨mem_tube_iff.mp h1, mem_tube_iff.mp h2, ?_⟩
  rw [fStar_fSph] at h3
  simpa [fSph] using h3

end Basin.Examples
