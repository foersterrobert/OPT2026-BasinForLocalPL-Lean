import Basin.Reach

/-!
# The exterior ball, and the sagitta of a chord

Two consequences of the reach that the sharp tangent-variation bound (R2) rests
on, both derived from Federer's proximal-normal inequality
(`Basin.Federer.federer_reach_proximal_normal_inequality_from_federer_48`) and
nothing else.

* `Basin.Federer.le_norm_sub_reachBallCenter` — **the exterior ball.**  If `x`
  lies in the reach tube and is off `S`, the open ball of radius `τ` centred at
  `z = p + (τ/dist(x,S))·(x - p)`, `p` the nearest point, misses `S`.  This is
  the empty-ball form of (R1): `S` avoids every tangent ball of radius `τ`.

* `Basin.Federer.infDist_midpoint_le` — **the sagitta.**  For `a, b ∈ S` with
  `|a-b| = 2δ < 2τ`, the midpoint of the chord is within `τ - √(τ² - δ²)` of
  `S`: the exact sagitta of a circular arc of radius `τ` on that chord.  This is
  Lemma 1 of Boissonnat–Lieutier–Wintraecken, and it is what makes their
  midpoint-refinement construction converge.

The proof of the sagitta is the two-sided ball estimate: `a` and `b` both lie
outside `B(z,τ)` and sit on *opposite* sides of the midpoint, so the two
first-order terms cancel when the estimates are added and only
`τ² ≤ (τ-d)² + δ²` survives.
-/

noncomputable section

open scoped Topology NNReal RealInnerProductSpace

namespace Basin

namespace Federer

variable {d : ℕ} {S : Set (E d)} {τ : ℝ}

/-- The centre of the exterior ball of radius `τ` supported by the normal ray
through `x`: `z = p + (τ/dist(x,S))·(x - p)`, with `p` the nearest point of `S`.
It is the point at distance exactly `τ` from `S` on that ray. -/
def reachBallCenter (hreach : HasReachAtLeast S τ) (x : E d) : E d :=
  nearestPointOfReach hreach x
    + (τ / Metric.infDist x S) • (x - nearestPointOfReach hreach x)

/-- **The exterior ball.**  Every point of `S` is at distance at least `τ` from
`reachBallCenter hreach x`; equivalently the open ball `B(z,τ)` misses `S`.

This is Federer's proximal-normal inequality read as a ball condition: with
`e = x - p` and `‖e‖ = dist(x,S)`, expanding `‖s - z‖²` turns
`⟪e, s - p⟫ ≤ (‖e‖/(2τ))‖s - p‖²` into `‖s - z‖² ≥ τ²`. -/
theorem le_norm_sub_reachBallCenter
    (hreach : HasReachAtLeast S τ) {x : E d} (hx : Metric.infDist x S < τ)
    (hx0 : 0 < Metric.infDist x S) {s : E d} (hs : s ∈ S) :
    τ ≤ ‖s - reachBallCenter hreach x‖ := by
  have hτ : 0 < τ := hreach.1
  set p : E d := nearestPointOfReach hreach x with hpdef
  set D : ℝ := Metric.infDist x S with hDdef
  have hD : ‖x - p‖ = D := nearestPointOfReach_norm_eq_infDist hreach hx
  -- (R1) at `x`, against the point `s`
  have hprox :
      ⟪x - p, s - p⟫ ≤ (‖x - p‖ / (2 * τ)) * ‖s - p‖ ^ 2 :=
    federer_reach_proximal_normal_inequality_from_federer_48 hreach hx hs
  -- `s - z = (s - p) - (τ/D) • (x - p)`
  have hz : s - reachBallCenter hreach x
      = (s - p) - (τ / D) • (x - p) := by
    simp only [reachBallCenter, ← hpdef, ← hDdef]
    abel
  have hcoef : (0:ℝ) < τ / D := by positivity
  -- `2(τ/D)⟪s-p, x-p⟫ ≤ ‖s-p‖²`, the proximal-normal inequality rescaled
  have hcross : 2 * (τ / D * ⟪s - p, x - p⟫) ≤ ‖s - p‖ ^ 2 := by
    have h1 : ⟪s - p, x - p⟫ ≤ (D / (2 * τ)) * ‖s - p‖ ^ 2 := by
      rw [hD] at hprox
      rw [real_inner_comm]
      exact hprox
    have h2 : τ / D * ⟪s - p, x - p⟫ ≤ τ / D * ((D / (2 * τ)) * ‖s - p‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h1 hcoef.le
    have h3 : τ / D * ((D / (2 * τ)) * ‖s - p‖ ^ 2) = ‖s - p‖ ^ 2 / 2 := by
      field_simp
    rw [h3] at h2
    linarith
  have hsq : τ ^ 2 ≤ ‖s - reachBallCenter hreach x‖ ^ 2 := by
    rw [hz, norm_sub_sq_real, real_inner_smul_right, norm_smul]
    have habs : ‖(τ / D : ℝ)‖ = τ / D := by
      rw [Real.norm_eq_abs, abs_of_pos hcoef]
    rw [habs, hD]
    -- `(τ/D)² D² = τ²`
    have hcancel : (τ / D * D) ^ 2 = τ ^ 2 := by
      field_simp
    nlinarith [hcancel, hcross]
  have hznn : (0:ℝ) ≤ ‖s - reachBallCenter hreach x‖ := norm_nonneg _
  nlinarith [hsq, hτ, hznn]

/-- The exterior ball centre sits at distance `τ - dist(x,S)` from `x`. -/
theorem norm_sub_reachBallCenter_self
    (hreach : HasReachAtLeast S τ) {x : E d} (hx : Metric.infDist x S < τ)
    (hx0 : 0 < Metric.infDist x S) :
    ‖x - reachBallCenter hreach x‖ = τ - Metric.infDist x S := by
  have hτ : 0 < τ := hreach.1
  set p : E d := nearestPointOfReach hreach x with hpdef
  set D : ℝ := Metric.infDist x S with hDdef
  have hD : ‖x - p‖ = D := nearestPointOfReach_norm_eq_infDist hreach hx
  have hz : x - reachBallCenter hreach x
      = (1 - τ / D) • (x - p) := by
    simp only [reachBallCenter, ← hpdef, ← hDdef, sub_smul, one_smul]
    abel
  rw [hz, norm_smul, hD, Real.norm_eq_abs]
  have hneg : (1 : ℝ) - τ / D ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hx0]; linarith
  rw [abs_of_nonpos hneg]
  field_simp
  ring

/-- **The sagitta of a chord** — Lemma 1 of Boissonnat–Lieutier–Wintraecken.

For `a, b ∈ S` with `‖b - a‖ = 2δ < 2τ`, the midpoint `m` of the chord lies
within `τ - √(τ² - δ²)` of `S`.  On a circle of radius `τ` this is an equality,
so the constant cannot be improved.

The proof is the exterior ball read at `a` and at `b`: writing `d = dist(m,S)`
and `z` for the ball centre through `m`, both `‖z-a‖ ≥ τ` and `‖z-b‖ ≥ τ`
expand with `‖z-m‖ = τ - d` and `‖m-a‖ = ‖m-b‖ = δ`, and `m - a = -(m - b)`
kills the two first-order terms when the estimates are added. -/
theorem infDist_midpoint_le
    (hreach : HasReachAtLeast S τ) {a b : E d} (ha : a ∈ S) (hb : b ∈ S)
    (hab : ‖b - a‖ < 2 * τ) :
    Metric.infDist (a + (2:ℝ)⁻¹ • (b - a)) S
      ≤ τ - Real.sqrt (τ ^ 2 - (‖b - a‖ / 2) ^ 2) := by
  have hτ : 0 < τ := hreach.1
  set m : E d := a + (2:ℝ)⁻¹ • (b - a) with hmdef
  set δ : ℝ := ‖b - a‖ / 2 with hδdef
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have hδτ : δ < τ := by rw [hδdef]; linarith
  -- `‖m - a‖ = ‖m - b‖ = δ`
  have hma : m - a = (2:ℝ)⁻¹ • (b - a) := by rw [hmdef]; abel
  have hmb : m - b = -((2:ℝ)⁻¹ • (b - a)) := by rw [hmdef]; module
  have hsmulnorm : ‖(2:ℝ)⁻¹ • (b - a)‖ = δ := by
    rw [norm_smul, hδdef, Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)]
    ring
  have hman : ‖m - a‖ = δ := by rw [hma]; exact hsmulnorm
  have hmbn : ‖m - b‖ = δ := by rw [hmb, norm_neg]; exact hsmulnorm
  -- the root is well defined and at most `τ`
  have hroot0 : 0 ≤ τ ^ 2 - δ ^ 2 := by nlinarith
  have hrootle : Real.sqrt (τ ^ 2 - δ ^ 2) ≤ τ := by
    have h := Real.sqrt_le_sqrt (show τ ^ 2 - δ ^ 2 ≤ τ ^ 2 by nlinarith)
    rwa [Real.sqrt_sq hτ.le] at h
  set D : ℝ := Metric.infDist m S with hDdef
  have hD0 : 0 ≤ D := Metric.infDist_nonneg
  -- `dist(m,S) ≤ δ < τ`
  have hDδ : D ≤ δ := by
    rw [hDdef, ← hman]
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := m) ha
  have hDτ : D < τ := lt_of_le_of_lt hDδ hδτ
  rcases eq_or_lt_of_le hD0 with hD0' | hDpos
  · -- `m ∈ S`: nothing to prove
    have hDz : D = 0 := hDdef.trans hD0'.symm
    linarith [hrootle, hDz]
  -- the exterior ball through `m`
  have hDpos' : 0 < Metric.infDist m S := by rw [← hDdef]; exact hDpos
  have hmτ : Metric.infDist m S < τ := by rw [← hDdef]; exact hDτ
  set z : E d := reachBallCenter hreach m with hzdef
  have hza := le_norm_sub_reachBallCenter hreach hmτ hDpos' ha
  have hzb := le_norm_sub_reachBallCenter hreach hmτ hDpos' hb
  have hzm : ‖m - z‖ = τ - D := by
    rw [hzdef, hDdef]
    exact norm_sub_reachBallCenter_self hreach hmτ hDpos'
  -- expand both, and add
  have hexp : ∀ s : E d, ‖s - z‖ ^ 2
      = ‖m - z‖ ^ 2 + 2 * ⟪m - z, s - m⟫ + ‖s - m‖ ^ 2 := by
    intro s
    have hsplit : s - z = (m - z) + (s - m) := by abel
    rw [hsplit, norm_add_sq_real]
  have hsum : ⟪m - z, a - m⟫ + ⟪m - z, b - m⟫ = 0 := by
    rw [← inner_add_right]
    have : (a - m) + (b - m) = -((m - a) + (m - b)) := by abel
    rw [this, hma, hmb]
    simp
  have hna : ‖a - m‖ = δ := by rw [← norm_neg, neg_sub]; exact hman
  have hnb : ‖b - m‖ = δ := by rw [← norm_neg, neg_sub]; exact hmbn
  have ha2 : τ ^ 2 ≤ (τ - D) ^ 2 + 2 * ⟪m - z, a - m⟫ + δ ^ 2 := by
    have h := hexp a
    rw [hzm, hna] at h
    nlinarith [hza, hτ, norm_nonneg (a - z)]
  have hb2 : τ ^ 2 ≤ (τ - D) ^ 2 + 2 * ⟪m - z, b - m⟫ + δ ^ 2 := by
    have h := hexp b
    rw [hzm, hnb] at h
    nlinarith [hzb, hτ, norm_nonneg (b - z)]
  have hkey : τ ^ 2 - δ ^ 2 ≤ (τ - D) ^ 2 := by linarith [ha2, hb2, hsum]
  have hfin : Real.sqrt (τ ^ 2 - δ ^ 2) ≤ τ - D := by
    have h := Real.sqrt_le_sqrt hkey
    rwa [Real.sqrt_sq (by linarith : (0:ℝ) ≤ τ - D)] at h
  linarith

end Federer

end Basin

end
