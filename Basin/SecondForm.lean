import Basin.AESegment

/-!
# The sharp curvature bound from a uniform second-order Taylor estimate

This file contains the analytic heart of the tangent-variation estimate (R2).

The geometric input, supplied by `Basin.GraphChart`, is a *uniform* Taylor
bound on a ball: `g` is a map with a candidate derivative field `Dg` such that

`‖g v' - g v - Dg v (v' - v)‖ ≤ c ‖v' - v‖²`.

The conclusion is that `Dg` is `2c`-Lipschitz — **with the constant `2c` and
not a multiple of it**.  That sharpness is the whole point: the crude
finite-difference bound `TaylorBound.lipschitz` proved below reaches only `6c`,
and the loss would show up directly in the radius `r⋆`.

The route is the classical one.  The Taylor bound makes `g` differentiable with
derivative `Dg`, and makes `Dg` Lipschitz with *some* constant; Rademacher then
gives a second derivative `B` almost everywhere.  On the diagonal the Taylor
bound reads `‖B a a‖ ≤ 2c‖a‖²`; `B` is symmetric by Clairaut, so polarization
upgrades this to `‖B‖ ≤ 2c` with no loss at all — the parallelogram law is an
identity.  Finally `Basin.AESegment` converts the a.e. bound on `B` back into a
genuine Lipschitz bound on `Dg`.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace Basin

open Federer

variable {d : ℕ}

/-! ### Polarization -/

/-- **Polarization.**  A *symmetric* bilinear map bounded by `K` on the diagonal
is bounded by `K` everywhere.  The parallelogram law makes this lossless, which
is exactly why the second-derivative route reaches the constant `1` in (R2)
while every finite-difference route does not. -/
theorem opNorm_le_of_diag {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : E d →L[ℝ] E d →L[ℝ] V} {K : ℝ} (hK : 0 ≤ K)
    (hsymm : ∀ a b : E d, B a b = B b a)
    (hdiag : ∀ a : E d, ‖B a a‖ ≤ K * ‖a‖ ^ 2) :
    ‖B‖ ≤ K := by
  -- the polarization identity
  have hpol : ∀ a b : E d, (4 : ℝ) • B a b = B (a + b) (a + b) - B (a - b) (a - b) := by
    intro a b
    have h1 : B (a + b) (a + b) = B a a + B a b + (B b a + B b b) := by
      rw [map_add, map_add]
      simp only [add_apply]
      abel
    have h2 : B (a - b) (a - b) = B a a - B a b - (B b a - B b b) := by
      rw [map_sub, map_sub]
      simp only [sub_apply]
      abel
    rw [h1, h2, hsymm b a]
    match_scalars <;> ring
  have hquad : ∀ a b : E d, (4 : ℝ) * ‖B a b‖ ≤ 2 * K * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    intro a b
    have h := hpol a b
    have hn : ‖(4 : ℝ) • B a b‖ = 4 * ‖B a b‖ := by
      rw [norm_smul]; simp
    have hle : ‖(4 : ℝ) • B a b‖ ≤ ‖B (a + b) (a + b)‖ + ‖B (a - b) (a - b)‖ := by
      rw [h]; exact norm_sub_le _ _
    have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      have := parallelogram_law_with_norm ℝ a b
      linarith
    have h1 := hdiag (a + b)
    have h2 := hdiag (a - b)
    rw [hn] at hle
    nlinarith [hle, h1, h2, hpar]
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun a => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  set lam : ℝ := Real.sqrt (‖b‖ / ‖a‖) with hlamdef
  have hlam : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlam2 : lam ^ 2 = ‖b‖ / ‖a‖ := Real.sq_sqrt (by positivity)
  have hscale : B (lam • a) (lam⁻¹ • b) = B a b := by
    rw [map_smul B lam a, smul_apply, map_smul, smul_smul,
      mul_inv_cancel₀ (ne_of_gt hlam), one_smul]
  have h := hquad (lam • a) (lam⁻¹ • b)
  rw [hscale, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hlam, abs_of_pos (inv_pos.mpr hlam)] at h
  have e1 : (lam * ‖a‖) ^ 2 = ‖a‖ * ‖b‖ := by
    rw [mul_pow, hlam2]; field_simp
  have e2 : (lam⁻¹ * ‖b‖) ^ 2 = ‖a‖ * ‖b‖ := by
    rw [mul_pow, inv_pow, hlam2]
    field_simp
  rw [e1, e2] at h
  linarith

/-! ### The uniform Taylor bound -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A *uniform* second-order Taylor bound for `g` with derivative field `Dg` on
the ball of radius `R`. -/
def TaylorBound (g : E d → V) (Dg : E d → (E d →L[ℝ] V)) (c R : ℝ) : Prop :=
  ∀ v ∈ Metric.ball (0 : E d) R, ∀ v' ∈ Metric.ball (0 : E d) R,
    ‖g v' - g v - Dg v (v' - v)‖ ≤ c * ‖v' - v‖ ^ 2

variable {g : E d → V} {Dg : E d → (E d →L[ℝ] V)} {c R : ℝ}

/-- A uniform Taylor bound makes `Dg` the honest derivative of `g`. -/
theorem TaylorBound.hasFDerivAt (htay : TaylorBound g Dg c R) (hc : 0 ≤ c)
    {v : E d} (hv : v ∈ Metric.ball (0 : E d) R) : HasFDerivAt g (Dg v) v := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hball : Metric.ball (0 : E d) R ∈ 𝓝 v := Metric.isOpen_ball.mem_nhds hv
  have hsmall : Metric.ball v (ε / (c + 1)) ∈ 𝓝 v :=
    Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [hball, hsmall] with v' hv' hv'2
  have h1 := htay v hv v' hv'
  have h2 : ‖v' - v‖ < ε / (c + 1) := by
    rw [Metric.mem_ball, dist_eq_norm] at hv'2; exact hv'2
  have h3 : c * ‖v' - v‖ ≤ ε := by
    have hlt : c * ‖v' - v‖ ≤ c * (ε / (c + 1)) :=
      mul_le_mul_of_nonneg_left h2.le hc
    have : c * (ε / (c + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith : (0:ℝ) < c + 1)]
      nlinarith [hε.le]
    linarith
  calc ‖g v' - g v - Dg v (v' - v)‖ ≤ c * ‖v' - v‖ ^ 2 := h1
    _ = (c * ‖v' - v‖) * ‖v' - v‖ := by ring
    _ ≤ ε * ‖v' - v‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)

/-- **Two-point form of the Taylor bound.**  The two expansions, based at `x`
and at `y`, evaluated at the same third point. -/
theorem TaylorBound.two_point (htay : TaylorBound g Dg c R)
    {x y w : E d} (hx : x ∈ Metric.ball (0 : E d) R) (hy : y ∈ Metric.ball (0 : E d) R)
    (hw : w ∈ Metric.ball (0 : E d) R) :
    ‖(Dg y - Dg x) (w - y)‖
      ≤ c * (‖w - x‖ ^ 2 + ‖w - y‖ ^ 2 + ‖y - x‖ ^ 2) := by
  have h1 := htay x hx w hw
  have h2 := htay y hy w hw
  have h3 := htay x hx y hy
  have hid : (Dg y - Dg x) (w - y)
      = ((g w - g x - Dg x (w - x)) - (g w - g y - Dg y (w - y)))
        - (g y - g x - Dg x (y - x)) := by
    have hlin : Dg x (w - x) = Dg x (w - y) + Dg x (y - x) := by
      rw [← map_add]; congr 1; abel
    simp only [sub_apply]
    rw [hlin]; abel
  rw [hid]
  refine le_trans (norm_sub_le _ _) ?_
  refine le_trans (add_le_add (norm_sub_le _ _) (le_refl _)) ?_
  linarith [h1, h2, h3]

/-- **The derivative field is Lipschitz.**  A crude constant (`6c`) suffices:
it is only used to feed Rademacher, and the *sharp* constant comes from the
second derivative. -/
theorem TaylorBound.lipschitz (htay : TaylorBound g Dg c R) (hc : 0 ≤ c)
    {x y : E d} (hx : ‖x‖ < R / 3) (hy : ‖y‖ < R / 3) :
    ‖Dg y - Dg x‖ ≤ 6 * c * ‖y - x‖ := by
  have hR : 0 < R := by have := norm_nonneg x; linarith
  have hxb : x ∈ Metric.ball (0 : E d) R := by
    simp only [Metric.mem_ball, dist_zero_right]; linarith
  have hyb : y ∈ Metric.ball (0 : E d) R := by
    simp only [Metric.mem_ball, dist_zero_right]; linarith
  rcases eq_or_ne y x with rfl | hne
  · simp
  have hδpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set w : E d := y + (‖y - x‖ / ‖u‖) • u with hw
  have hwy : w - y = (‖y - x‖ / ‖u‖) • u := by rw [hw]; abel
  have hwyn : ‖w - y‖ = ‖y - x‖ := by
    rw [hwy, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp
  have h2 : ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
  have hwb : w ∈ Metric.ball (0 : E d) R := by
    simp only [Metric.mem_ball, dist_zero_right]
    have h1 : ‖w‖ ≤ ‖y‖ + ‖w - y‖ := by
      calc ‖w‖ = ‖y + (w - y)‖ := by congr 1; abel
        _ ≤ ‖y‖ + ‖w - y‖ := norm_add_le _ _
    rw [hwyn] at h1; linarith
  have hwx : ‖w - x‖ ≤ 2 * ‖y - x‖ := by
    calc ‖w - x‖ = ‖(w - y) + (y - x)‖ := by congr 1; abel
      _ ≤ ‖w - y‖ + ‖y - x‖ := norm_add_le _ _
      _ = 2 * ‖y - x‖ := by rw [hwyn]; ring
  have hkey := htay.two_point hxb hyb hwb
  rw [hwyn] at hkey
  rw [hwy] at hkey
  have hsm : ‖(Dg y - Dg x) ((‖y - x‖ / ‖u‖) • u)‖
      = (‖y - x‖ / ‖u‖) * ‖(Dg y - Dg x) u‖ := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hsm] at hkey
  have hsq : ‖w - x‖ ^ 2 ≤ (2 * ‖y - x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hwx 2
  have hbound : (‖y - x‖ / ‖u‖) * ‖(Dg y - Dg x) u‖ ≤ c * (6 * ‖y - x‖ ^ 2) := by
    nlinarith [hkey, hsq, hc]
  rw [div_mul_eq_mul_div, div_le_iff₀ hun] at hbound
  nlinarith [hbound, hδpos, hun]

/-- **The diagonal two-point bound.**  Adding the two Taylor expansions, based
at `x` and at `y` and evaluated at each other, the values of `g` cancel. -/
theorem TaylorBound.diag (htay : TaylorBound g Dg c R)
    {x y : E d} (hx : x ∈ Metric.ball (0 : E d) R) (hy : y ∈ Metric.ball (0 : E d) R) :
    ‖(Dg y - Dg x) (y - x)‖ ≤ 2 * c * ‖y - x‖ ^ 2 := by
  have h1 := htay x hx y hy
  have h2 := htay y hy x hx
  have hxy : ‖x - y‖ = ‖y - x‖ := norm_sub_rev _ _
  rw [hxy] at h2
  have hid : (Dg y - Dg x) (y - x)
      = (g y - g x - Dg x (y - x)) + (g x - g y - Dg y (x - y)) := by
    have hneg : Dg y (x - y) = - Dg y (y - x) := by rw [← map_neg]; congr 1; abel
    simp only [sub_apply]
    rw [hneg]; abel
  rw [hid]
  calc ‖(g y - g x - Dg x (y - x)) + (g x - g y - Dg y (x - y))‖
      ≤ ‖g y - g x - Dg x (y - x)‖ + ‖g x - g y - Dg y (x - y)‖ := norm_add_le _ _
    _ ≤ 2 * c * ‖y - x‖ ^ 2 := by linarith

set_option maxHeartbeats 1000000 in
-- the symmetric difference quotient is re-elaborated at three scales
/-- **The diagonal of the second derivative.**  At a point where the derivative
field is itself differentiable, `‖B a a‖ ≤ 2c‖a‖²`.  The symmetric difference
`Dg(v+ta) - Dg(v-ta)` is controlled by `TaylorBound.diag` and converges to
`2t·B a`; no integration is needed. -/
theorem TaylorBound.norm_second_diag_le (htay : TaylorBound g Dg c R) (_hc : 0 ≤ c)
    {v : E d} (hv : v ∈ Metric.ball (0 : E d) R) {B : E d →L[ℝ] E d →L[ℝ] V}
    (hB : HasFDerivAt Dg B v) (a : E d) :
    ‖B a a‖ ≤ 2 * c * ‖a‖ ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hden : (0:ℝ) < 2 * ‖a‖ ^ 2 := by nlinarith [hna]
  have hvb : ‖v‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hv
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- the little-o form of the second derivative
  have hlo : ∀ᶠ y in 𝓝 v,
      ‖Dg y - Dg v - B (y - v)‖ ≤ (ε / (2 * ‖a‖ ^ 2)) * ‖y - v‖ := by
    exact Asymptotics.isLittleO_iff.mp hB.isLittleO (div_pos hε hden)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hlo
  set t : ℝ := min (δ / (2 * ‖a‖)) ((R - ‖v‖) / (2 * ‖a‖)) with htdef
  have ht0 : 0 < t := lt_min (div_pos hδ0 (by positivity)) (div_pos (by linarith) (by positivity))
  have hta1 : t * ‖a‖ ≤ δ / 2 := by
    have h : t ≤ δ / (2 * ‖a‖) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [h]
  have hta2 : t * ‖a‖ ≤ (R - ‖v‖) / 2 := by
    have h : t ≤ (R - ‖v‖) / (2 * ‖a‖) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [h]
  have htan : ‖t • a‖ = t * ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  -- the two symmetric points
  have hplus : v + t • a ∈ Metric.ball (0 : E d) R := by
    simp only [Metric.mem_ball, dist_zero_right]
    calc ‖v + t • a‖ ≤ ‖v‖ + ‖t • a‖ := norm_add_le _ _
      _ = ‖v‖ + t * ‖a‖ := by rw [htan]
      _ < R := by linarith
  have hminus : v - t • a ∈ Metric.ball (0 : E d) R := by
    simp only [Metric.mem_ball, dist_zero_right]
    calc ‖v - t • a‖ ≤ ‖v‖ + ‖t • a‖ := norm_sub_le _ _
      _ = ‖v‖ + t * ‖a‖ := by rw [htan]
      _ < R := by linarith
  have hdp : dist (v + t • a) v < δ := by
    rw [dist_eq_norm]
    have : v + t • a - v = t • a := by abel
    rw [this, htan]; linarith
  have hdm : dist (v - t • a) v < δ := by
    rw [dist_eq_norm]
    have : v - t • a - v = -(t • a) := by abel
    rw [this, norm_neg, htan]; linarith
  have hp := hδ hdp
  have hm := hδ hdm
  have ep : v + t • a - v = t • a := by abel
  have em : v - t • a - v = -(t • a) := by abel
  rw [ep, htan] at hp
  rw [em, norm_neg, htan] at hm
  -- the symmetric difference is close to `2t · B a`
  have hBsm : B (t • a) = t • B a := map_smul _ _ _
  have hBsm' : B (-(t • a)) = -(t • B a) := by rw [map_neg, hBsm]
  rw [hBsm] at hp
  rw [hBsm'] at hm
  have hdiff : ‖(Dg (v + t • a) - Dg (v - t • a)) - (2 * t) • B a‖
      ≤ 2 * ((ε / (2 * ‖a‖ ^ 2)) * (t * ‖a‖)) := by
    have hid : (Dg (v + t • a) - Dg (v - t • a)) - (2 * t) • B a
        = (Dg (v + t • a) - Dg v - t • B a)
          - (Dg (v - t • a) - Dg v - -(t • B a)) := by
      rw [two_mul, add_smul]; abel
    rw [hid]
    refine le_trans (norm_sub_le _ _) ?_
    linarith [hp, hm]
  -- and it is controlled by the diagonal Taylor bound
  have hdg := htay.diag hminus hplus
  have hsub : (v + t • a) - (v - t • a) = (2 * t) • a := by
    rw [two_mul, add_smul]; abel
  rw [hsub] at hdg
  have hnsub : ‖(2 * t) • a‖ = 2 * t * ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hnsub] at hdg
  have happ : ‖(Dg (v + t • a) - Dg (v - t • a)) ((2 * t) • a)‖
      = 2 * t * ‖(Dg (v + t • a) - Dg (v - t • a)) a‖ := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [happ] at hdg
  have hkey : ‖(Dg (v + t • a) - Dg (v - t • a)) a‖ ≤ 4 * c * t * ‖a‖ ^ 2 := by
    have h2t : (0:ℝ) < 2 * t := by positivity
    nlinarith [hdg, h2t]
  -- combine
  have hBa : ‖(2 * t) • B a a‖ ≤ 4 * c * t * ‖a‖ ^ 2 + ε * t := by
    have hop : ‖((Dg (v + t • a) - Dg (v - t • a)) - (2 * t) • B a) a‖
        ≤ ‖(Dg (v + t • a) - Dg (v - t • a)) - (2 * t) • B a‖ * ‖a‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hsplit : ((Dg (v + t • a) - Dg (v - t • a)) - (2 * t) • B a) a
        = (Dg (v + t • a) - Dg (v - t • a)) a - (2 * t) • B a a := by
      simp
    rw [hsplit] at hop
    have hrhs : ‖(Dg (v + t • a) - Dg (v - t • a)) - (2 * t) • B a‖ * ‖a‖ ≤ ε * t := by
      have h1 : 2 * ((ε / (2 * ‖a‖ ^ 2)) * (t * ‖a‖)) * ‖a‖ = ε * t := by
        field_simp
      nlinarith [hdiff, norm_nonneg a,
        mul_le_mul_of_nonneg_right hdiff (norm_nonneg a)]
    have htri : ‖(2 * t) • B a a‖
        ≤ ‖(Dg (v + t • a) - Dg (v - t • a)) a‖
          + ‖(Dg (v + t • a) - Dg (v - t • a)) a - (2 * t) • B a a‖ := by
      have h := norm_sub_le ((Dg (v + t • a) - Dg (v - t • a)) a)
        ((Dg (v + t • a) - Dg (v - t • a)) a - (2 * t) • B a a)
      have hid : (Dg (v + t • a) - Dg (v - t • a)) a
          - ((Dg (v + t • a) - Dg (v - t • a)) a - (2 * t) • B a a)
          = (2 * t) • B a a := by abel
      rwa [hid] at h
    linarith [hkey, hop, hrhs, htri]
  have hnB : ‖(2 * t) • B a a‖ = 2 * t * ‖B a a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hnB] at hBa
  nlinarith [hBa, ht0, hε.le]

set_option maxHeartbeats 1000000 in
-- Rademacher, Clairaut and polarization are chained in one proof
/-- **The sharp Lipschitz bound.**  From a uniform Taylor bound with constant
`c`, the derivative field is `2c`-Lipschitz.  This is the statement whose
constant must be exact: it is what turns Federer's `‖q-p‖²/(2τ)` into the
tangent variation `‖p-q‖/τ`. -/
theorem TaylorBound.lipschitz_sharp [FiniteDimensional ℝ V] [CompleteSpace V]
    (htay : TaylorBound g Dg c R) (hc : 0 ≤ c)
    {x y : E d} (hx : ‖x‖ < R / 3) (hy : ‖y‖ < R / 3) :
    ‖Dg y - Dg x‖ ≤ 2 * c * ‖y - x‖ := by
  have hR : 0 < R := by have := norm_nonneg x; linarith
  have hsub : ∀ z : E d, ‖z‖ < R / 3 → z ∈ Metric.ball (0 : E d) R := by
    intro z hz; simp only [Metric.mem_ball, dist_zero_right]; linarith
  -- Rademacher on the smaller ball
  have hms : MeasurableSet (Metric.ball (0 : E d) (R / 3)) :=
    Metric.isOpen_ball.measurableSet
  have hmem : ∀ z ∈ Metric.ball (0 : E d) (R / 3), ‖z‖ < R / 3 := by
    intro z hz; simpa [Metric.mem_ball, dist_zero_right] using hz
  have hlip : ∀ p ∈ Metric.ball (0 : E d) (R / 3), ∀ q ∈ Metric.ball (0 : E d) (R / 3),
      ‖Dg p - Dg q‖ ≤ 6 * c * ‖p - q‖ := fun p hp q hq =>
    htay.lipschitz hc (hmem q hq) (hmem p hp)
  have hlipOn : LipschitzOnWith (Real.toNNReal (6 * c)) Dg
      (Metric.ball (0 : E d) (R / 3)) := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine le_trans (hlip p hp q hq) ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hrad := hlipOn.ae_differentiableWithinAt
    (μ := (MeasureTheory.volume : MeasureTheory.Measure (E d))) hms
  rw [MeasureTheory.ae_restrict_iff' hms] at hrad
  -- the a.e. bound on the second derivative
  have hae : ∀ᵐ z : E d, z ∈ Metric.ball (0 : E d) (R / 3) →
      ∃ D : E d →L[ℝ] (E d →L[ℝ] V), HasFDerivAt Dg D z ∧ ‖D‖ ≤ 2 * c := by
    filter_upwards [hrad] with z hz hzs
    have hdiff : DifferentiableAt ℝ Dg z :=
      (hz hzs).differentiableAt (Metric.isOpen_ball.mem_nhds hzs)
    refine ⟨fderiv ℝ Dg z, hdiff.hasFDerivAt, ?_⟩
    refine opNorm_le_of_diag (by positivity) ?_ ?_
    · intro a b
      have hev : ∀ᶠ w in 𝓝 z, HasFDerivAt g (Dg w) w := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (hsub z (hmem z hzs))] with w hw
        exact htay.hasFDerivAt hc hw
      exact second_derivative_symmetric_of_eventually_of_real hev hdiff.hasFDerivAt a b
    · intro a
      exact htay.norm_second_diag_le hc (hsub z (hmem z hzs)) hdiff.hasFDerivAt a
  -- and the a.e. mean-value inequality
  have hxb : x ∈ Metric.ball (0 : E d) (R / 3) := by
    simpa [Metric.mem_ball, dist_zero_right] using hx
  have hyb : y ∈ Metric.ball (0 : E d) (R / 3) := by
    simpa [Metric.mem_ball, dist_zero_right] using hy
  have := norm_sub_le_of_ae_fderiv_le (F := Dg) (M := 6 * c) (K := 2 * c) (R := R / 3)
    (by positivity) (by positivity) hlip hae hy hx
  rwa [] at this

end Basin
