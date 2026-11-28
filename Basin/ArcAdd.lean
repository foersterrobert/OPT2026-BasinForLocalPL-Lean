import Basin.ChordArc

/-!
# The arc-length comparison — towards Boissonnat–Lieutier–Wintraecken, Lemma 3

Write `arcOf τ t = 2τ·arcsin(t/(2τ))` for the length of the arc of a circle of
radius `τ` subtending a chord of length `t`.  The midpoint refinement of
Boissonnat–Lieutier–Wintraecken needs

  `arcOf τ ‖a-p‖ + arcOf τ ‖b-p‖ ≤ arcOf τ ‖b-a‖`,

`p` being the nearest point of `S` to the midpoint of `[a,b]`.  Summed over a
dyadic level this says the total arc length never increases under refinement,
which — since `t ≤ arcOf τ t` — bounds every polygonal length by
`arcOf τ ‖b-a‖`, and that is the chord–arc theorem.

Boissonnat–Lieutier–Wintraecken prove this by a planar comparison against a
point on the circle with a matched distance ratio (their Lemma 2).  No plane
geometry is needed.  Writing `2δ = ‖b-a‖`, `w = ‖p - m‖` and
`ζ = ⟪b-a, p-m⟫`, so that

  `‖a-p‖² = δ² + ζ + w²`,  `‖b-p‖² = δ² - ζ + w²`,  `ζ² ≤ 4δ²w²`,

the inequality is equivalent, after taking a sine and squaring twice, to

  `[(δ²+w²)² - ζ²]·(τ²-δ²) ≤ τ²·(δ²-w²)²`,

and dropping `ζ² ≥ 0` leaves a statement that is *equivalent* to the sagitta
bound `w ≤ ρ = τ - √(τ²-δ²)`: with `h = √(τ²-δ²)` it reads
`w²(τ+h) ≤ δ²(τ-h)`, and `δ²(τ-h) = ρ²(τ+h)` because `ρ(τ+h) = τ² - h² = δ²`.

So the sagitta bound is not merely sufficient for the comparison — it is exactly
what the comparison asserts.  Equality holds at `w = ρ`, `ζ = 0`, which is the
circle, as it must.
-/

noncomputable section

open scoped Topology NNReal RealInnerProductSpace

namespace Basin

namespace Federer

/-- The arc of a circle of radius `τ` subtending a chord of length `t`. -/
def arcOf (τ t : ℝ) : ℝ := 2 * τ * Real.arcsin (t / (2 * τ))

/-- A chord is no longer than its arc. -/
theorem le_arcOf {τ t : ℝ} (hτ : 0 < τ) (ht0 : 0 ≤ t) (ht : t ≤ 2 * τ) :
    t ≤ arcOf τ t := by
  rw [arcOf]
  have hx0 : 0 ≤ t / (2 * τ) := by positivity
  have hx1 : t / (2 * τ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  -- `x ≤ arcsin x` for `x ∈ [0,1]`, since `sin y ≤ y`
  have hkey : t / (2 * τ) ≤ Real.arcsin (t / (2 * τ)) := by
    rcases eq_or_lt_of_le hx0 with h0 | h0
    · rw [← h0]; simp
    have hs : Real.sin (Real.arcsin (t / (2 * τ))) = t / (2 * τ) :=
      Real.sin_arcsin (by linarith) hx1
    have hpos : 0 < Real.arcsin (t / (2 * τ)) := Real.arcsin_pos.mpr h0
    have := Real.sin_lt hpos
    linarith [hs, this]
  calc t = 2 * τ * (t / (2 * τ)) := by field_simp
    _ ≤ 2 * τ * Real.arcsin (t / (2 * τ)) := by
        exact mul_le_mul_of_nonneg_left hkey (by positivity)

set_option maxHeartbeats 1600000 in
-- the comparison is a double squaring of an inequality between two square
-- roots; each stage needs its own positivity side conditions
/-- **Boissonnat–Lieutier–Wintraecken, Lemma 3, refinement step in scalar form.**

Given `2δ = ‖b-a‖`, `w = ‖p - m‖ ≤ ρ`, `ζ = ⟪b-a, p-m⟫`, and `u`, `v` the two
half-chords, the arcs add subadditively.  The Cauchy–Schwarz bound
`ζ² ≤ 4δ²w²` is not needed: `u, v ≥ 0` already forces `|ζ| ≤ δ² + w²`.

All the analysis of the refinement step lives here; the geometry is supplied by
`Basin.Federer.arcOf_add_le`. -/
theorem arcsin_add_arcsin_le {τ δ w ζ u v : ℝ} (hτ : 0 < τ)
    (hδ0 : 0 ≤ δ) (hδτ : 2 * δ ≤ τ)
    (hw0 : 0 ≤ w) (hwρ : w ≤ τ - Real.sqrt (τ ^ 2 - δ ^ 2))
    (hu : u ^ 2 = δ ^ 2 + ζ + w ^ 2) (hu0 : 0 ≤ u)
    (hv : v ^ 2 = δ ^ 2 - ζ + w ^ 2) (hv0 : 0 ≤ v) :
    Real.arcsin (u / (2 * τ)) + Real.arcsin (v / (2 * τ))
      ≤ Real.arcsin (δ / τ) := by
  set h : ℝ := Real.sqrt (τ ^ 2 - δ ^ 2) with hhdef
  have hδ2 : δ ^ 2 ≤ τ ^ 2 := by nlinarith
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have hhsq : h ^ 2 = τ ^ 2 - δ ^ 2 := Real.sq_sqrt (by linarith)
  have hhτ : h ≤ τ := by nlinarith [hh0, hhsq, hδ0]
  set ρ : ℝ := τ - h with hρdef
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; linarith
  -- `ρ(τ+h) = δ²`
  have hρid : ρ * (τ + h) = δ ^ 2 := by
    rw [hρdef]; nlinarith [hhsq]
  -- `ρ ≤ δ`
  have hρδ : ρ ≤ δ := by nlinarith [hρid, hρ0, hδ0, hh0, hτ]
  have hwδ : w ≤ δ := le_trans hwρ hρδ
  -- **the reduced algebraic inequality**
  have hred : ((δ ^ 2 + w ^ 2) ^ 2 - ζ ^ 2) * (τ ^ 2 - δ ^ 2)
      ≤ τ ^ 2 * (δ ^ 2 - w ^ 2) ^ 2 := by
    have hw2 : w ^ 2 * (τ + h) ≤ δ ^ 2 * (τ - h) := by
      have hwρ2 : w ^ 2 ≤ ρ ^ 2 := by nlinarith [hwρ, hw0, hρ0]
      have : ρ ^ 2 * (τ + h) = δ ^ 2 * (τ - h) := by
        rw [← hρid, hρdef]; ring
      nlinarith [hwρ2, hh0, hτ, this]
    -- `(δ²+w²)h ≤ τ(δ²-w²)`, then square
    have hstep : (δ ^ 2 + w ^ 2) * h ≤ τ * (δ ^ 2 - w ^ 2) := by nlinarith [hw2]
    have hnn : 0 ≤ δ ^ 2 - w ^ 2 := by nlinarith [hwδ, hw0, hδ0]
    have hsq : ((δ ^ 2 + w ^ 2) * h) ^ 2 ≤ (τ * (δ ^ 2 - w ^ 2)) ^ 2 := by
      have hl : 0 ≤ (δ ^ 2 + w ^ 2) * h := by positivity
      nlinarith [hstep, hl]
    have hexp : ((δ ^ 2 + w ^ 2) * h) ^ 2 = (δ ^ 2 + w ^ 2) ^ 2 * (τ ^ 2 - δ ^ 2) := by
      rw [mul_pow, hhsq]
    nlinarith [hsq, hexp, sq_nonneg ζ, hδ2]
  -- the two half-chords are bounded by `2δ ≤ τ`
  have huv : u ^ 2 ≤ 4 * δ ^ 2 ∧ v ^ 2 ≤ 4 * δ ^ 2 := by
    constructor
    · nlinarith [hu, hv, hwδ, hw0, hδ0, sq_nonneg v]
    · nlinarith [hu, hv, hwδ, hw0, hδ0, sq_nonneg u]
  have hule : u ≤ 2 * δ := by nlinarith [huv.1, hu0, hδ0]
  have hvle : v ≤ 2 * δ := by nlinarith [huv.2, hv0, hδ0]
  -- everything sits in the range where `sin` is increasing
  have hu2τ : u / (2 * τ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hv2τ : v / (2 * τ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hu2τ0 : 0 ≤ u / (2 * τ) := by positivity
  have hv2τ0 : 0 ≤ v / (2 * τ) := by positivity
  have hδτ0 : 0 ≤ δ / τ := by positivity
  have hδτ1 : δ / τ ≤ 1 := by rw [div_le_one hτ]; linarith
  -- `√(4τ² - y²)` in normalized form
  have hsqrtrw : ∀ y : ℝ, 0 ≤ y → y ≤ 2 * τ →
      2 * τ * Real.sqrt (1 - (y / (2 * τ)) ^ 2) = Real.sqrt (4 * τ ^ 2 - y ^ 2) := by
    intro y hy0 hy
    have h2 : 2 * τ * Real.sqrt (1 - (y / (2 * τ)) ^ 2)
        = Real.sqrt ((2 * τ) ^ 2 * (1 - (y / (2 * τ)) ^ 2)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [h2]
    congr 1
    field_simp
    ring
  -- the key inequality between the two square roots
  have hu2τ' : u ≤ 2 * τ := by linarith
  have hv2τ' : v ≤ 2 * τ := by linarith
  have hUnn : (0:ℝ) ≤ 4 * τ ^ 2 - u ^ 2 := by nlinarith [hule, hu0, hδτ]
  have hVnn : (0:ℝ) ≤ 4 * τ ^ 2 - v ^ 2 := by nlinarith [hvle, hv0, hδτ]
  have hmain : u * Real.sqrt (4 * τ ^ 2 - v ^ 2)
      + v * Real.sqrt (4 * τ ^ 2 - u ^ 2) ≤ 4 * τ * δ := by
    set G : ℝ := u ^ 2 * v ^ 2 with hGdef
    set K : ℝ := 4 * τ ^ 2 * (δ ^ 2 - w ^ 2) + G with hKdef
    have hGval : G = (δ ^ 2 + w ^ 2) ^ 2 - ζ ^ 2 := by rw [hGdef, hu, hv]; ring
    have hG0 : 0 ≤ G := by rw [hGdef]; positivity
    have hdw : 0 ≤ δ ^ 2 - w ^ 2 := by nlinarith [hwδ, hw0, hδ0]
    have hK0 : 0 ≤ K := by rw [hKdef]; positivity
    -- `G·H ≤ K²`
    have hGH : G * ((4 * τ ^ 2 - u ^ 2) * (4 * τ ^ 2 - v ^ 2)) ≤ K ^ 2 := by
      have hHval : (4 * τ ^ 2 - u ^ 2) * (4 * τ ^ 2 - v ^ 2)
          = 16 * τ ^ 4 - 8 * τ ^ 2 * (δ ^ 2 + w ^ 2) + G := by
        rw [hGdef, hu, hv]; ring
      rw [hHval, hKdef, hGval]
      nlinarith [hred, sq_nonneg τ, hτ]
    -- hence `√(G·H) ≤ K`
    have hroot : Real.sqrt (G * ((4 * τ ^ 2 - u ^ 2) * (4 * τ ^ 2 - v ^ 2))) ≤ K := by
      have h := Real.sqrt_le_sqrt hGH
      rwa [Real.sqrt_sq hK0] at h
    -- `√(G·H) = u·v·√((4τ²-u²)(4τ²-v²))`
    have huv : Real.sqrt G = u * v := by
      rw [hGdef, show u ^ 2 * v ^ 2 = (u * v) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hsplit : Real.sqrt (G * ((4 * τ ^ 2 - u ^ 2) * (4 * τ ^ 2 - v ^ 2)))
        = u * v * Real.sqrt ((4 * τ ^ 2 - u ^ 2) * (4 * τ ^ 2 - v ^ 2)) := by
      rw [Real.sqrt_mul hG0, huv]
    have hprod : Real.sqrt (4 * τ ^ 2 - u ^ 2) * Real.sqrt (4 * τ ^ 2 - v ^ 2)
        = Real.sqrt ((4 * τ ^ 2 - u ^ 2) * (4 * τ ^ 2 - v ^ 2)) :=
      (Real.sqrt_mul hUnn _).symm
    -- square the target
    have hXY0 : 0 ≤ u * Real.sqrt (4 * τ ^ 2 - v ^ 2)
        + v * Real.sqrt (4 * τ ^ 2 - u ^ 2) := by positivity
    have hsq : (u * Real.sqrt (4 * τ ^ 2 - v ^ 2)
        + v * Real.sqrt (4 * τ ^ 2 - u ^ 2)) ^ 2 ≤ (4 * τ * δ) ^ 2 := by
      have hexp : (u * Real.sqrt (4 * τ ^ 2 - v ^ 2)
          + v * Real.sqrt (4 * τ ^ 2 - u ^ 2)) ^ 2
          = u ^ 2 * (4 * τ ^ 2 - v ^ 2) + v ^ 2 * (4 * τ ^ 2 - u ^ 2)
            + 2 * (u * v * Real.sqrt ((4 * τ ^ 2 - u ^ 2) * (4 * τ ^ 2 - v ^ 2))) := by
        have e1 : Real.sqrt (4 * τ ^ 2 - v ^ 2) ^ 2 = 4 * τ ^ 2 - v ^ 2 :=
          Real.sq_sqrt hVnn
        have e2 : Real.sqrt (4 * τ ^ 2 - u ^ 2) ^ 2 = 4 * τ ^ 2 - u ^ 2 :=
          Real.sq_sqrt hUnn
        linear_combination u ^ 2 * e1 + v ^ 2 * e2 + 2 * u * v * hprod
      rw [hexp, ← hsplit]
      have hUV : u ^ 2 * (4 * τ ^ 2 - v ^ 2) + v ^ 2 * (4 * τ ^ 2 - u ^ 2)
          = 8 * τ ^ 2 * (δ ^ 2 + w ^ 2) - 2 * G := by
        rw [hGdef, hu, hv]; ring
      have hRHS : (4 * τ * δ) ^ 2
          = 8 * τ ^ 2 * (δ ^ 2 + w ^ 2) - 2 * G + 2 * K := by
        rw [hKdef]; ring
      linarith [hroot, hUV, hRHS, hGdef]
    have hfin := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hXY0, Real.sqrt_sq (by positivity)] at hfin
  -- from the chord inequality to the angle inequality
  have hsinsum : Real.sin (Real.arcsin (u / (2 * τ)) + Real.arcsin (v / (2 * τ)))
      ≤ Real.sin (Real.arcsin (δ / τ)) := by
    rw [Real.sin_add, Real.sin_arcsin (by linarith) (by linarith),
      Real.sin_arcsin (by linarith) (by linarith), Real.cos_arcsin, Real.cos_arcsin,
      Real.sin_arcsin (by linarith) hδτ1]
    have hlhs : u / (2 * τ) * Real.sqrt (1 - (v / (2 * τ)) ^ 2)
        + Real.sqrt (1 - (u / (2 * τ)) ^ 2) * (v / (2 * τ))
        = (u * Real.sqrt (4 * τ ^ 2 - v ^ 2)
            + v * Real.sqrt (4 * τ ^ 2 - u ^ 2)) / (4 * τ ^ 2) := by
      rw [← hsqrtrw v hv0 hv2τ', ← hsqrtrw u hu0 hu2τ']
      field_simp
      ring
    rw [hlhs, div_le_div_iff₀ (by positivity) hτ]
    nlinarith [hmain, hτ]
  -- both angles lie in `[0, π/2]`, and `sin` is increasing there
  have hAB : Real.arcsin (u / (2 * τ)) + Real.arcsin (v / (2 * τ)) ≤ Real.pi / 2 := by
    have h1 : Real.arcsin (u / (2 * τ)) ≤ Real.arcsin (1 / 2) :=
      Real.arcsin_le_arcsin hu2τ
    have h2 : Real.arcsin (v / (2 * τ)) ≤ Real.arcsin (1 / 2) :=
      Real.arcsin_le_arcsin hv2τ
    have h3 : Real.arcsin (1 / 2) ≤ Real.pi / 4 := by
      rw [Real.arcsin_le_iff_le_sin ⟨by norm_num, by norm_num⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        Real.sin_pi_div_four]
      have h2le : (1:ℝ) ≤ Real.sqrt 2 := by
        rw [show (1:ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    linarith
  have hAB0 : 0 ≤ Real.arcsin (u / (2 * τ)) + Real.arcsin (v / (2 * τ)) := by
    have := Real.arcsin_nonneg.mpr hu2τ0
    have := Real.arcsin_nonneg.mpr hv2τ0
    linarith
  by_contra hcon
  push Not at hcon
  have hlt : Real.sin (Real.arcsin (δ / τ))
      < Real.sin (Real.arcsin (u / (2 * τ)) + Real.arcsin (v / (2 * τ))) := by
    refine Real.strictMonoOn_sin ⟨by linarith [Real.arcsin_nonneg.mpr hδτ0,
      Real.pi_pos], Real.arcsin_le_pi_div_two _⟩ ⟨by linarith, hAB⟩ hcon
  linarith [hsinsum, hlt]

variable {d : ℕ} {S : Set (E d)} {τ : ℝ}

set_option maxHeartbeats 800000 in
-- the two half-chord expansions and the sagitta are fed to the scalar lemma
/-- **Boissonnat–Lieutier–Wintraecken, Lemma 3, refinement step.**  Refining a
chord of `S` at the projection of its midpoint does not increase the total arc
length:

  `arcOf τ ‖a-p‖ + arcOf τ ‖b-p‖ ≤ arcOf τ ‖b-a‖`,   `p = π((a+b)/2)`.

The geometry enters only through the sagitta bound `Basin.Federer.infDist_midpoint_le`
and the two expansions `‖a-p‖² = δ² + ζ + w²`, `‖b-p‖² = δ² - ζ + w²`; the rest
is `Basin.Federer.arcsin_add_arcsin_le`. -/
theorem arcOf_add_le (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ) :
    arcOf τ ‖a - nearestPointOfReach hreach (a + (2 : ℝ)⁻¹ • (b - a))‖
      + arcOf τ ‖b - nearestPointOfReach hreach (a + (2 : ℝ)⁻¹ • (b - a))‖
      ≤ arcOf τ ‖b - a‖ := by
  have hτ : 0 < τ := hreach.1
  set m : E d := a + (2 : ℝ)⁻¹ • (b - a) with hmdef
  set δ : ℝ := ‖b - a‖ / 2 with hδdef
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have hδτ : 2 * δ ≤ τ := by rw [hδdef]; linarith
  -- the midpoint lies well inside the reach tube
  have hmτ : Metric.infDist m S < τ := by
    have h : Metric.infDist m S ≤ δ := by
      have hd := Metric.infDist_le_dist_of_mem (x := m) ha
      rw [dist_eq_norm] at hd
      refine le_trans hd (le_of_eq ?_)
      have : m - a = (2 : ℝ)⁻¹ • (b - a) := by rw [hmdef]; abel
      rw [this, norm_smul, hδdef, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ) < (2 : ℝ)⁻¹)]
      ring
    linarith
  set p : E d := nearestPointOfReach hreach m with hpdef
  set z : E d := p - m with hzdef
  set w : ℝ := ‖z‖ with hwdef
  have hw0 : 0 ≤ w := norm_nonneg _
  -- the sagitta bound
  have hwρ : w ≤ τ - Real.sqrt (τ ^ 2 - δ ^ 2) := by
    have hz : w = Metric.infDist m S := by
      rw [hwdef, hzdef, ← norm_neg, neg_sub, hpdef]
      exact nearestPointOfReach_norm_eq_infDist hreach hmτ
    rw [hz, hδdef]
    exact infDist_midpoint_le hreach ha hb (by linarith)
  -- the two half-chord expansions
  set ζ : ℝ := ⟪b - a, z⟫ with hζdef
  have hhalf : ‖(2 : ℝ)⁻¹ • (b - a)‖ = δ := by
    rw [norm_smul, hδdef, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < (2 : ℝ)⁻¹)]
    ring
  have hae : a - p = -((2 : ℝ)⁻¹ • (b - a) + z) := by
    rw [hzdef, hmdef]; abel
  have hbe : b - p = (2 : ℝ)⁻¹ • (b - a) - z := by
    rw [hzdef, hmdef]; module
  have hu : ‖a - p‖ ^ 2 = δ ^ 2 + ζ + w ^ 2 := by
    rw [hae, norm_neg, norm_add_sq_real, hhalf, hwdef, hζdef,
      real_inner_smul_left]
    ring
  have hv : ‖b - p‖ ^ 2 = δ ^ 2 - ζ + w ^ 2 := by
    rw [hbe, norm_sub_sq_real, hhalf, hwdef, hζdef, real_inner_smul_left]
    ring
  -- apply the scalar comparison and rescale
  have hmain := arcsin_add_arcsin_le hτ hδ0 hδτ hw0 hwρ hu (norm_nonneg _)
    hv (norm_nonneg _)
  rw [arcOf, arcOf, arcOf]
  have hrw : ‖b - a‖ / (2 * τ) = δ / τ := by rw [hδdef]; ring
  rw [hrw]
  linarith [mul_le_mul_of_nonneg_left hmain (by positivity : (0:ℝ) ≤ 2 * τ)]

end Federer

end Basin

end
