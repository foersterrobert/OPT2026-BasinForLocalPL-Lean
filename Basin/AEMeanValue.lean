import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Rademacher

/-!
# The mean-value inequality from an **almost everywhere** derivative bound

Mathlib's mean-value inequalities (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`
and relatives) all require the derivative to exist at *every* point, and its
fundamental theorem of calculus (`intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`)
requires `∀ x ∈ Ioo a b`.  For a `C^{1,1}` object the derivative of the
derivative exists only almost everywhere (Rademacher), so neither applies.

This file supplies the missing step:

`f` Lipschitz on `ℝ`, differentiable a.e. with `‖f'‖ ≤ K` a.e.
⟹ `‖f b - f a‖ ≤ K (b - a)`.

The proof avoids covering arguments entirely.  Write
`F_n t := (f (t + hₙ) - f t)/hₙ` for `hₙ ↓ 0`.  Lipschitzness bounds `‖F_n‖`
by the Lipschitz constant *uniformly*, so dominated convergence applies, and
`F_n → f'` a.e.; meanwhile the translation identity turns `∫_a^b F_n` into
`hₙ⁻¹(∫_b^{b+hₙ} f - ∫_a^{a+hₙ} f)`, which tends to `f b - f a` by continuity.
Hence `∫_a^b f' = f b - f a`, and the bound follows from
`‖∫ g‖ ≤ ∫ ‖g‖`.
-/

noncomputable section

open MeasureTheory intervalIntegral Filter Topology Set

namespace Basin

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The difference quotient of `f` at scale `h`. -/
def diffQuot (f : ℝ → V) (h : ℝ) (t : ℝ) : V := h⁻¹ • (f (t + h) - f t)

omit [CompleteSpace V] in
/-- Lipschitzness bounds every difference quotient, uniformly in `h > 0`. -/
theorem norm_diffQuot_le {f : ℝ → V} {M : ℝ} (_hM : 0 ≤ M)
    (hlip : ∀ x y : ℝ, ‖f x - f y‖ ≤ M * |x - y|) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ‖diffQuot f h t‖ ≤ M := by
  have h1 : ‖f (t + h) - f t‖ ≤ M * h := by
    have := hlip (t + h) t
    rwa [show t + h - t = h by ring, abs_of_pos hh] at this
  rw [diffQuot, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hh]
  rw [inv_mul_le_iff₀ hh]
  linarith

omit [CompleteSpace V] in
/-- At a point of differentiability the difference quotients converge to the
derivative, along any positive null sequence. -/
theorem tendsto_diffQuot {f : ℝ → V} {t : ℝ} (hd : DifferentiableAt ℝ f t)
    {h : ℕ → ℝ} (hpos : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => diffQuot f (h n) t) atTop (𝓝 (deriv f t)) := by
  have hdd : HasDerivAt f (deriv f t) t := hd.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at hdd
  have hto : Tendsto (fun n => t + h n) atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun n => t + h n) atTop (𝓝 (t + 0)) :=
        tendsto_const_nhds.add h0
      simpa using this
    · filter_upwards with n
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hc
      exact absurd (by linarith [hpos n] : (0:ℝ) < 0) (lt_irrefl 0)
  have := hdd.comp hto
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, diffQuot, slope, vsub_eq_sub]
  rw [show t + h n - t = h n by ring]

/-! ## The two halves of the argument -/

omit [CompleteSpace V] in
/-- Every difference quotient of a Lipschitz function is continuous. -/
theorem continuous_diffQuot {f : ℝ → V} (hc : Continuous f) (h : ℝ) :
    Continuous (diffQuot f h) := by
  refine continuous_const_smul _ |>.comp ?_
  exact (hc.comp (continuous_id.add continuous_const)).sub hc

omit [CompleteSpace V] in
/-- `∫_a^b (f(t+h) - f t)/h dt = h⁻¹ (∫_b^{b+h} f - ∫_a^{a+h} f)`. -/
theorem integral_diffQuot {f : ℝ → V} (hc : Continuous f) (a b h : ℝ) :
    ∫ t in a..b, diffQuot f h t
      = h⁻¹ • ((∫ t in b..b + h, f t) - (∫ t in a..a + h, f t)) := by
  have hi : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v =>
    (hc.intervalIntegrable u v)
  have hshift : (∫ t in a..b, f (t + h)) = ∫ t in a + h..b + h, f t :=
    intervalIntegral.integral_comp_add_right f h
  have hsplit1 : (∫ t in a..b + h, f t) = (∫ t in a..a + h, f t) + ∫ t in a + h..b + h, f t :=
    (intervalIntegral.integral_add_adjacent_intervals (hi a (a + h)) (hi (a + h) (b + h))).symm
  have hsplit2 : (∫ t in a..b + h, f t) = (∫ t in a..b, f t) + ∫ t in b..b + h, f t :=
    (intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b (b + h))).symm
  have hmain : (∫ t in a..b, diffQuot f h t)
      = h⁻¹ • ((∫ t in a..b, f (t + h)) - ∫ t in a..b, f t) := by
    simp only [diffQuot]
    rw [intervalIntegral.integral_smul]
    congr 1
    exact intervalIntegral.integral_sub
      ((hc.comp (continuous_id.add continuous_const)).intervalIntegrable a b) (hi a b)
  rw [hmain, hshift]
  congr 1
  linear_combination (norm := abel) hsplit2 - hsplit1

/-- `h⁻¹ ∫_c^{c+h} f → f c`: the fundamental theorem of calculus at a point of
continuity. -/
theorem tendsto_avg {f : ℝ → V} (hc : Continuous f) (c : ℝ) {h : ℕ → ℝ}
    (hpos : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => (h n)⁻¹ • ∫ t in c..c + h n, f t) atTop (𝓝 (f c)) := by
  have hd : HasDerivAt (fun u => ∫ t in c..u, f t) (f c) c :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hto : Tendsto (fun n => c + h n) atTop (𝓝[≠] c) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun n => c + h n) atTop (𝓝 (c + 0)) := tendsto_const_nhds.add h0
      simpa using this
    · filter_upwards with n
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hcc
      exact absurd (by linarith [hpos n] : (0:ℝ) < 0) (lt_irrefl 0)
  refine ((hd.comp hto).congr fun n => ?_)
  simp only [Function.comp_apply, slope, vsub_eq_sub]
  rw [show c + h n - c = h n by ring, intervalIntegral.integral_same, sub_zero]

/-! ## The mean-value inequality -/

/-- **The mean-value inequality from an a.e. derivative bound.**  If `f` is
`M`-Lipschitz and, almost everywhere, differentiable with `‖f'‖ ≤ K`, then `f`
increments by at most `K` per unit length.  Mathlib's mean-value theorems all
require the derivative to exist *everywhere*; this is the a.e. version. -/
theorem norm_sub_le_of_ae_deriv_le {f : ℝ → V} {M K a b : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hlip : ∀ x y : ℝ, ‖f x - f y‖ ≤ M * |x - y|)
    (hae : ∀ᵐ t : ℝ, DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ K) :
    ‖f b - f a‖ ≤ K * (b - a) := by
  have hc : Continuous f := by
    refine LipschitzWith.continuous (K := Real.toNNReal M) ?_
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, Real.dist_eq]
    exact le_trans (hlip x y)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hpos : ∀ n : ℕ, (0:ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- (1) the difference quotients integrate to a telescoping expression
  have hAlim : Tendsto (fun n : ℕ => ∫ t in a..b, diffQuot f (1 / ((n : ℝ) + 1)) t)
      atTop (𝓝 (f b - f a)) := by
    have hEq : (fun n : ℕ => ∫ t in a..b, diffQuot f (1 / ((n : ℝ) + 1)) t)
        = fun n : ℕ => ((1 / ((n : ℝ) + 1))⁻¹ • ∫ t in b..b + 1 / ((n : ℝ) + 1), f t)
            - (1 / ((n : ℝ) + 1))⁻¹ • ∫ t in a..a + 1 / ((n : ℝ) + 1), f t := by
      funext n; rw [integral_diffQuot hc, smul_sub]
    rw [hEq]
    exact (tendsto_avg hc b hpos h0).sub (tendsto_avg hc a hpos h0)
  -- (2) the excess over `K` tends to `0`
  have hHcont : ∀ n : ℕ,
      Continuous (fun t => max (‖diffQuot f (1 / ((n : ℝ) + 1)) t‖ - K) 0) := fun n =>
    ((continuous_diffQuot hc _).norm.sub continuous_const).max continuous_const
  have hHlim : Tendsto
      (fun n : ℕ => ∫ t in a..b, max (‖diffQuot f (1 / ((n : ℝ) + 1)) t‖ - K) 0)
      atTop (𝓝 0) := by
    have key := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := a) (b := b) (f := fun _ : ℝ => (0:ℝ))
      (ι := ℕ) (l := atTop)
      (F := fun n : ℕ => fun t => max (‖diffQuot f (1 / ((n : ℝ) + 1)) t‖ - K) 0)
      (bound := fun _ => M + K)
      (Filter.Eventually.of_forall fun n => (hHcont n).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun t _ => by
        have h1 : ‖diffQuot f (1 / ((n : ℝ) + 1)) t‖ ≤ M :=
          norm_diffQuot_le hM hlip (hpos n) t
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith) (by linarith))
      intervalIntegrable_const
      (by
        filter_upwards [hae] with t ht _
        obtain ⟨hdiff, hder⟩ := ht
        have hlim : Tendsto (fun n : ℕ => max (‖diffQuot f (1 / ((n : ℝ) + 1)) t‖ - K) 0)
            atTop (𝓝 (max (‖deriv f t‖ - K) 0)) :=
          ((tendsto_diffQuot hdiff hpos h0).norm.sub
            tendsto_const_nhds).max tendsto_const_nhds
        have hz : max (‖deriv f t‖ - K) 0 = 0 := max_eq_right (by linarith)
        rw [hz] at hlim
        exact hlim)
    simpa using key
  -- (3) assemble
  have hbound : ∀ n : ℕ, ‖∫ t in a..b, diffQuot f (1 / ((n : ℝ) + 1)) t‖
      ≤ K * (b - a) + ∫ t in a..b, max (‖diffQuot f (1 / ((n : ℝ) + 1)) t‖ - K) 0 := by
    intro n
    have h1 : ‖∫ t in a..b, diffQuot f (1 / ((n : ℝ) + 1)) t‖
        ≤ ∫ t in a..b, ‖diffQuot f (1 / ((n : ℝ) + 1)) t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have h2 : ∀ t, ‖diffQuot f (1 / ((n : ℝ) + 1)) t‖
        ≤ K + max (‖diffQuot f (1 / ((n : ℝ) + 1)) t‖ - K) 0 := by
      intro t
      rcases le_total (‖diffQuot f (1 / ((n : ℝ) + 1)) t‖ - K) 0 with hc' | hc'
      · rw [max_eq_right hc']; linarith
      · rw [max_eq_left hc']; linarith
    have h3 : (∫ t in a..b, ‖diffQuot f (1 / ((n : ℝ) + 1)) t‖)
        ≤ ∫ t in a..b, (K + max (‖diffQuot f (1 / ((n : ℝ) + 1)) t‖ - K) 0) :=
      intervalIntegral.integral_mono_on hab
        ((continuous_diffQuot hc _).norm.intervalIntegrable a b)
        ((continuous_const.add (hHcont n)).intervalIntegrable a b) fun t _ => h2 t
    have h4 : (∫ t in a..b, (K + max (‖diffQuot f (1 / ((n : ℝ) + 1)) t‖ - K) 0))
        = K * (b - a) + ∫ t in a..b, max (‖diffQuot f (1 / ((n : ℝ) + 1)) t‖ - K) 0 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hHcont n).intervalIntegrable a b), intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith [h1, h3, h4.le, h4.ge]
  have hlimR : Tendsto
      (fun n : ℕ => K * (b - a)
        + ∫ t in a..b, max (‖diffQuot f (1 / ((n : ℝ) + 1)) t‖ - K) 0)
      atTop (𝓝 (K * (b - a))) := by simpa using tendsto_const_nhds.add hHlim
  exact le_of_tendsto_of_tendsto' hAlim.norm hlimR hbound

end Basin
