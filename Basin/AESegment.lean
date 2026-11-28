import Basin.AEMeanValue
import Basin.Reach
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# From an almost-everywhere derivative bound on `R^d` to a Lipschitz bound

Rademacher gives differentiability *almost everywhere on the space*, but a
mean-value argument runs along a **segment**, which is itself a null set: the
a.e. hypothesis says nothing about it.  The standard repair is Fubini: for a
fixed direction `u` and almost every base point `z`, the set of times `t` with
`z + t·u` in a given null set is itself Lebesgue-null.  This file carries that
out.

`ae_line_notMem` is the Fubini statement.  `norm_sub_le_of_ae_fderiv_le`
combines it with the one-dimensional a.e. mean-value inequality of
`Basin.AEMeanValue` and a limit `z → 0`: on a ball, an a.e. bound `‖DF‖ ≤ K`
upgrades a merely Lipschitz `F` to a `K`-Lipschitz one.  This is the step that
turns the a.e. curvature bound of the chart into the sharp tangent-variation
estimate (R2).
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Basin

open Federer

variable {d : ℕ}

/-! ### Fubini: almost every line misses a null set -/

/-- **Fubini for null sets.**  If `Z` is Lebesgue-null then for almost every
base point `z` the line `t ↦ z + t·u` meets `Z` in a one-dimensional null set.
The proof reads the product measure of `{(t,z) : z + t·u ∈ Z}` in both orders:
in the `t`-first order every slice is a translate of `Z`, hence null. -/
theorem ae_line_notMem {Z : Set (E d)} (hZ : volume Z = 0) (u : E d) :
    ∀ᵐ z : E d, ∀ᵐ t : ℝ, z + t • u ∉ Z := by
  obtain ⟨Z', hZZ', hmZ', hZ'0⟩ := exists_measurable_superset_of_null hZ
  set A : Set (ℝ × E d) := {q : ℝ × E d | q.2 + q.1 • u ∈ Z'} with hA
  have hmeas : Measurable fun q : ℝ × E d => q.2 + q.1 • u := by fun_prop
  have hmA : MeasurableSet A := hmeas hmZ'
  -- every `t`-slice is a translate of `Z'`
  have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' A) = 0 := by
    intro t
    have hrw : Prod.mk t ⁻¹' A = (fun z : E d => z + t • u) ⁻¹' Z' := rfl
    rw [hrw, measure_preimage_add_right]
    exact hZ'0
  have hAnull : (volume.prod volume) A = 0 :=
    MeasureTheory.Measure.measure_prod_null_of_ae_null hmA
      (Filter.Eventually.of_forall hslice)
  -- swap the factors and read the `z`-slices
  have hswap : ((volume : Measure (E d)).prod (volume : Measure ℝ))
      (Prod.swap ⁻¹' A) = 0 := by
    rw [MeasureTheory.MeasurePreserving.measure_preimage
      (MeasureTheory.Measure.measurePreserving_swap
        (μ := (volume : Measure (E d))) (ν := (volume : Measure ℝ)))
      hmA.nullMeasurableSet]
    exact hAnull
  have hz := MeasureTheory.Measure.measure_ae_null_of_prod_null hswap
  filter_upwards [hz] with z hzz
  have hrw : Prod.mk z ⁻¹' (Prod.swap ⁻¹' A) = {t : ℝ | z + t • u ∈ Z'} := rfl
  rw [hrw] at hzz
  have hzz' : volume {t : ℝ | z + t • u ∈ Z'} = 0 := hzz
  have hae' : ∀ᵐ t : ℝ, z + t • u ∉ Z' := by
    rw [MeasureTheory.ae_iff]; simpa using hzz'
  filter_upwards [hae'] with t ht hcon
  exact ht (hZZ' hcon)

/-- Almost every translate of a base point is a good starting point for a line
avoiding a null set. -/
theorem exists_good_translate {Z : Set (E d)} (hZ : volume Z = 0) (u x : E d)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ w : E d, ‖w - x‖ < ρ ∧ ∀ᵐ t : ℝ, w + t • u ∉ Z := by
  have hline1 : volume {z : E d | ¬ ∀ᵐ t : ℝ, z + t • u ∉ Z} = 0 :=
    MeasureTheory.ae_iff.mp (ae_line_notMem hZ u)
  by_contra hcon
  have hsub : Metric.ball x ρ ⊆ {z : E d | ¬ ∀ᵐ t : ℝ, z + t • u ∉ Z} := by
    intro z hz hgood
    refine hcon ⟨z, ?_, hgood⟩
    rwa [Metric.mem_ball, dist_eq_norm] at hz
  exact absurd (measure_mono_null hsub hline1)
    (Metric.measure_ball_pos volume x hρ).ne'

/-! ### Clamping a parameter to `[0,1]` -/

/-- `clamp t = max 0 (min 1 t)`, the retraction of `ℝ` onto `[0,1]`.  It keeps
the curve inside the ball for *every* real time, which is what lets the
one-dimensional mean-value inequality be applied without a domain side
condition. -/
def clamp (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clamp_mem (t : ℝ) : clamp t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_zero : clamp 0 = 0 := by simp [clamp]

theorem clamp_one : clamp 1 = 1 := by simp [clamp]

theorem clamp_lipschitz (s t : ℝ) : |clamp s - clamp t| ≤ |s - t| := by
  rw [abs_le]
  constructor <;> simp only [clamp, min_def, max_def] <;> split_ifs <;>
    linarith [le_abs_self (s - t), neg_abs_le (s - t)]

/-! ### The multi-dimensional a.e. mean-value inequality -/

set_option maxHeartbeats 1000000 in
-- the Fubini slice and the mean-value bound are elaborated together
/-- **An a.e. bound on the derivative is a Lipschitz bound.**  `F` is Lipschitz
on a ball and has derivative of norm at most `K` at almost every point of it;
then `F` is `K`-Lipschitz there.

The segment from `x` to `y` may itself lie inside the exceptional set, so the
bound is first proved along a *translated* segment, which by `ae_line_notMem`
avoids the exceptional set for almost every translation, and the translation is
then sent to `0`. -/
theorem norm_sub_le_of_ae_fderiv_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : E d → V} {M K R : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hlip : ∀ x ∈ Metric.ball (0 : E d) R, ∀ y ∈ Metric.ball (0 : E d) R,
      ‖F x - F y‖ ≤ M * ‖x - y‖)
    (hae : ∀ᵐ x : E d, x ∈ Metric.ball (0 : E d) R →
      ∃ D : E d →L[ℝ] V, HasFDerivAt F D x ∧ ‖D‖ ≤ K)
    {x y : E d} (hx : ‖x‖ < R) (hy : ‖y‖ < R) :
    ‖F x - F y‖ ≤ K * ‖x - y‖ := by
  classical
  set u : E d := y - x with hu
  set δ : ℝ := R - max ‖x‖ ‖y‖ with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]; rcases max_cases ‖x‖ ‖y‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set ρ : ℝ := min δ (ε / (2 * M + 1)) with hρ
  have hρ0 : 0 < ρ := lt_min hδ0 (by positivity)
  obtain ⟨w, hwb, hwz⟩ := exists_good_translate
    (Z := {a : E d | ¬ (a ∈ Metric.ball (0 : E d) R →
      ∃ D : E d →L[ℝ] V, HasFDerivAt F D a ∧ ‖D‖ ≤ K)})
    (MeasureTheory.ae_iff.mp hae) u x hρ0
  set z : E d := w - x with hzdef
  have hznorm : ‖z‖ < ρ := by simpa [hzdef] using hwb
  have hzδ : ‖z‖ < δ := lt_of_lt_of_le hznorm (min_le_left _ _)
  have hwx : w = x + z := by rw [hzdef]; abel
  -- the translated segment stays inside the ball
  have hseg : ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → ‖w + t • u‖ < R := by
    intro t ht
    have h1 : w + t • u = z + ((1 - t) • x + t • y) := by rw [hwx, hu]; module
    have h2 : ‖(1 - t) • x + t • y‖ ≤ max ‖x‖ ‖y‖ := by
      have h := norm_add_le ((1 - t) • x) (t • y)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [ht.2] : (0:ℝ) ≤ 1 - t), abs_of_nonneg ht.1] at h
      nlinarith [ht.1, ht.2, norm_nonneg x, norm_nonneg y,
        le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖]
    calc ‖w + t • u‖ = ‖z + ((1 - t) • x + t • y)‖ := by rw [h1]
      _ ≤ ‖z‖ + ‖(1 - t) • x + t • y‖ := norm_add_le _ _
      _ < δ + max ‖x‖ ‖y‖ := by linarith
      _ = R := by rw [hδ]; ring
  set γ : ℝ → E d := fun t => w + (clamp t) • u with hγ
  have hγball : ∀ t : ℝ, γ t ∈ Metric.ball (0 : E d) R := by
    intro t
    have := hseg _ (clamp_mem t)
    simpa [Metric.mem_ball, dist_eq_norm, hγ] using this
  set φ : ℝ → V := fun t => F (γ t) with hφ
  have hφlip : ∀ s t : ℝ, ‖φ s - φ t‖ ≤ (M * ‖u‖) * |s - t| := by
    intro s t
    have h1 : ‖φ s - φ t‖ ≤ M * ‖γ s - γ t‖ := hlip _ (hγball s) _ (hγball t)
    have h2 : γ s - γ t = (clamp s - clamp t) • u := by
      simp only [hγ]; rw [sub_smul]; abel
    rw [h2, norm_smul, Real.norm_eq_abs] at h1
    have h3 : M * ‖u‖ * |clamp s - clamp t| ≤ M * ‖u‖ * |s - t| :=
      mul_le_mul_of_nonneg_left (clamp_lipschitz s t) (by positivity)
    have h4 : M * (|clamp s - clamp t| * ‖u‖) = M * ‖u‖ * |clamp s - clamp t| := by ring
    linarith [h1, h3, h4.le, h4.ge]
  have hφae : ∀ᵐ t : ℝ, DifferentiableAt ℝ φ t ∧ ‖deriv φ t‖ ≤ K * ‖u‖ := by
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by
      rw [MeasureTheory.ae_iff]; simp
    have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by
      rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hwz, hne0, hne1] with t ht ht0 ht1
    rcases lt_trichotomy t 0 with hlt | heq | hgt
    · have hloc : φ =ᶠ[𝓝 t] fun _ => F w := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        simp only [Set.mem_Iio] at hs
        simp only [hφ, hγ, clamp]
        rw [min_eq_right (by linarith : s ≤ 1), max_eq_left (le_of_lt hs), zero_smul,
          add_zero]
      refine ⟨(differentiableAt_const _).congr_of_eventuallyEq hloc, ?_⟩
      rw [hloc.deriv_eq, deriv_const]
      simpa using mul_nonneg hK (norm_nonneg u)
    · exact absurd heq ht0
    · rcases lt_trichotomy t 1 with hlt1 | heq1 | hgt1
      · -- the interior case: the clamp is the identity nearby
        have hloc : γ =ᶠ[𝓝 t] fun s => w + s • u := by
          filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Set.Ioo (0:ℝ) 1 from ⟨hgt, hlt1⟩)]
            with s hs
          simp only [hγ, clamp]
          rw [min_eq_right hs.2.le, max_eq_right hs.1.le]
        have hd0 : HasDerivAt (fun s : ℝ => w + s • u) u t := by
          have := ((hasDerivAt_id t).smul_const u).const_add w
          simpa using this
        have hγd : HasDerivAt γ u t := hd0.congr_of_eventuallyEq hloc
        have hγt : γ t = w + t • u := by
          simp only [hγ, clamp]; rw [min_eq_right hlt1.le, max_eq_right hgt.le]
        have hmem : γ t ∈ Metric.ball (0 : E d) R := hγball t
        obtain ⟨D, hD, hDK⟩ : ∃ D : E d →L[ℝ] V, HasFDerivAt F D (γ t) ∧ ‖D‖ ≤ K := by
          have hnot := ht
          simp only [not_not] at hnot
          rw [hγt]; exact hnot (hγt ▸ hmem)
        have hφd : HasDerivAt φ (D u) t := hD.comp_hasDerivAt t hγd
        refine ⟨hφd.differentiableAt, ?_⟩
        rw [hφd.deriv]
        exact le_trans (D.le_opNorm u)
          (mul_le_mul_of_nonneg_right hDK (norm_nonneg u))
      · exact absurd heq1 ht1
      · have hloc : φ =ᶠ[𝓝 t] fun _ => F (w + u) := by
          filter_upwards [Ioi_mem_nhds hgt1] with s hs
          simp only [Set.mem_Ioi] at hs
          simp only [hφ, hγ, clamp]
          rw [min_eq_left hs.le, max_eq_right zero_le_one, one_smul]
        refine ⟨(differentiableAt_const _).congr_of_eventuallyEq hloc, ?_⟩
        rw [hloc.deriv_eq, deriv_const]
        simpa using mul_nonneg hK (norm_nonneg u)
  have hmain := norm_sub_le_of_ae_deriv_le (f := φ) (a := 0) (b := 1)
    (M := M * ‖u‖) (K := K * ‖u‖) zero_le_one (by positivity) (by positivity)
    hφlip hφae
  have hφ1 : φ 1 = F (w + u) := by simp [hφ, hγ, clamp_one]
  have hφ0 : φ 0 = F w := by simp [hφ, hγ, clamp_zero]
  rw [hφ1, hφ0] at hmain
  -- transfer back to `x` and `y`
  have hxb : x ∈ Metric.ball (0 : E d) R := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hyb : y ∈ Metric.ball (0 : E d) R := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hwb' : w ∈ Metric.ball (0 : E d) R := by
    have := hγball 0; simpa [hγ, clamp_zero] using this
  have hwub : w + u ∈ Metric.ball (0 : E d) R := by
    have := hγball 1; simpa [hγ, clamp_one] using this
  have e1 : ‖F x - F w‖ ≤ M * ‖z‖ := by
    have := hlip x hxb w hwb'
    have hrw : ‖x - w‖ = ‖z‖ := by rw [hzdef]; rw [← norm_neg]; congr 1; abel
    rwa [hrw] at this
  have e2 : ‖F (w + u) - F y‖ ≤ M * ‖z‖ := by
    have := hlip (w + u) hwub y hyb
    have hrw : ‖w + u - y‖ = ‖z‖ := by rw [hzdef, hu]; congr 1; abel
    rwa [hrw] at this
  have hun : ‖u‖ = ‖x - y‖ := by rw [hu, ← norm_neg]; congr 1; abel
  have hfin : ‖F x - F y‖ ≤ M * ‖z‖ + (K * ‖u‖ * (1 - 0)) + M * ‖z‖ := by
    calc ‖F x - F y‖ ≤ ‖F x - F w‖ + ‖F w - F y‖ := by
          have : F x - F y = (F x - F w) + (F w - F y) := by abel
          rw [this]; exact norm_add_le _ _
      _ ≤ ‖F x - F w‖ + (‖F w - F (w + u)‖ + ‖F (w + u) - F y‖) := by
          have : F w - F y = (F w - F (w + u)) + (F (w + u) - F y) := by abel
          rw [this]
          have hna := norm_add_le (F w - F (w + u)) (F (w + u) - F y)
          linarith
      _ ≤ M * ‖z‖ + ((K * ‖u‖ * (1 - 0)) + M * ‖z‖) := by
          refine add_le_add e1 (add_le_add ?_ e2)
          rw [norm_sub_rev]
          exact hmain
      _ = M * ‖z‖ + (K * ‖u‖ * (1 - 0)) + M * ‖z‖ := by ring
  have hzε : 2 * M * ‖z‖ ≤ ε := by
    have h1 : ‖z‖ ≤ ε / (2 * M + 1) := le_of_lt (lt_of_lt_of_le hznorm (min_le_right _ _))
    have h2 : 2 * M * ‖z‖ ≤ 2 * M * (ε / (2 * M + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 2 * M * (ε / (2 * M + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith : (0:ℝ) < 2 * M + 1)]
      nlinarith [hε.le, hM]
    linarith
  rw [hun] at hfin
  linarith

end Basin
