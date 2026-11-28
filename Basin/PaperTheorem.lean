import Basin.Main
import Basin.Numeric

/-!
# Theorem 1 of the paper, verbatim

The paper's Theorem 1 concludes three things:

  `x_n ∈ U`,  `x'_n ∈ U`,  `f(x_n) - f⋆ ≤ 2(1-(1-θ)a)^n (f(x₀) - f⋆)`

together with `(1-(1-θ)a)^n ≤ exp(-(1-θ)^{3/2} n / √κ)`.

`basin_paper` below is exactly that statement.  The factor `2` comes from
the initialization bound (5): with `v₀ = 0`,

  `Λ₀ = (f(x₀)-f⋆) + (μ̄/2)‖e₀‖² ≤ 2(f(x₀)-f⋆)`,

because quadratic growth gives `(5μ/12)dist(x₀,S)² ≤ f(x₀)-f⋆` — the constant
Lemma 3 (growth bound) delivers — and `μ̄ = (1-θ)μ ≤ (5/6)μ` at the paper's `θ = 1/2`.
-/

noncomputable section

open scoped NNReal

namespace Basin

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

/-- **the initialization bound (5).**  `Λ₀ ≤ 2(f(x₀)-f⋆)`. -/
theorem lyap_zero_le_two_gap (G : ReachFrame S τ ω) (f : E d → ℝ)
    {η ρ Lc SL μ mubar a th : ℝ} (x₀ : E d)
    (hSL : SL ^ 2 = Lc) (hLc : 0 < Lc) (hetaLc : η * Lc = 1)
    (hmubar : mubar = (1 - th) * μ) (hadef : a = Real.sqrt (mubar * η))
    (hth0 : 1 / 6 ≤ th) (hth1 : th ≤ 1) (hmu : 0 < μ)
    (hx₀ : x₀ ∈ halfTube S ω)
    (hQG : ∀ y ∈ halfTube S ω, 5 * μ / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f) :
    basinLyap G f (a * SL) (lam a) η ρ (⟨x₀, 0⟩ : NesterovState d) 0
      ≤ 2 * (f x₀ - fStar f) := by
  rw [basinLyap_zero]
  have hη0 : 0 < η := by
    have : η = 1 / Lc := by rw [eq_div_iff hLc.ne']; exact hetaLc
    rw [this]; positivity
  have hmubar0 : 0 ≤ mubar := by rw [hmubar]; nlinarith
  -- `(a·√L)² = μ̄`
  have hsq : (a * SL) ^ 2 = mubar := by
    rw [mul_pow, hSL, hadef,
      Real.sq_sqrt (mul_nonneg hmubar0 hη0.le)]
    field_simp
    linear_combination mubar * hetaLc
  rw [hsq]
  -- `‖e₀‖ = dist(x₀,S)` and quadratic growth
  have hd : ‖G.nres x₀‖ = Metric.infDist x₀ S := G.proj_dist x₀ hx₀
  have hqg := hQG x₀ hx₀
  rw [hd]
  set D := Metric.infDist x₀ S with hD
  have hDsq : 0 ≤ D ^ 2 := sq_nonneg D
  have hhalf : 0 ≤ μ * D ^ 2 / 2 := by positivity
  have hkey : mubar * D ^ 2 / 2 ≤ f x₀ - fStar f := by
    have h1 : mubar * D ^ 2 / 2 = (1 - th) * (μ * D ^ 2 / 2) := by
      rw [hmubar]; ring
    rw [h1]
    calc (1 - th) * (μ * D ^ 2 / 2) ≤ (5 / 6) * (μ * D ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hhalf
      _ = 5 * μ / 12 * D ^ 2 := by ring
      _ ≤ f x₀ - fStar f := hqg
  linarith

/-- **The rate, in the paper's form.**  With `a = √(1-θ)/√κ`,
`(1-(1-θ)a)^n ≤ exp(-(1-θ)^{3/2} n/√κ)`. -/
theorem basin_paper_rate {th a kap : ℝ} (hth0 : 0 ≤ th) (hth : th ≤ 1 / 2)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (_hkap : 0 < kap)
    (ha : a = Real.sqrt (1 - th) / Real.sqrt kap) (n : ℕ) :
    (1 - (1 - th) * a) ^ n
      ≤ Real.exp (-((1 - th) * Real.sqrt (1 - th) / Real.sqrt kap * n)) := by
  have hrw : (1 - th) * a = (1 - th) * Real.sqrt (1 - th) / Real.sqrt kap := by
    rw [ha]; ring
  rw [← hrw]
  exact basin_rate hth0 hth ha0 ha1 n

set_option maxHeartbeats 1000000 in
-- the assembly is instantiated at `θ = 1/2` in one `exact`
/-- **Theorem 1 of the paper.**  Under (A1)–(A4), the parameter tuning, the
budget of (8) and the entry condition, the Nesterov iterates started at `(x₀,0)` never
leave the tube and satisfy `f(x_n) - f⋆ ≤ 2(1-(1-θ)a)^n (f(x₀)-f⋆)`. -/
theorem basin_paper (G : ReachFrame S τ ω)
    {f : E d → ℝ} {L : ℝ≥0} {η ρ Lc SL μ mubar a ap th r ε el : ℝ} {x₀ : E d}
    (hLcL : Lc = (L : ℝ)) (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL)
    (hetaLc : η * Lc = 1) (hmu : 0 < μ) (hmuLc : μ ≤ Lc)
    (hth0 : 0 < th) (hth : th ≤ 1 / 2) (hth6 : 1 / 6 ≤ th)
    (hmubar : mubar = (1 - th) * μ) (hadef : a = Real.sqrt (mubar * η))
    (ha0 : 0 < a) (ha1 : a < 1)
    (hapdef : ap = Real.sqrt (μ * η)) (hrho : ρ = (1 - a) / (1 + a))
    (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    (hbdd : BddBelow (Set.range f))
    (hQG : ∀ y ∈ halfTube S ω, 5 * μ / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f)
    (haim : ∀ y ∈ halfTube S ω,
      @inner ℝ _ _ (gradient f y) (G.nres y)
        ≥ f y - fStar f + mubar / 2 * ‖G.nres y‖ ^ 2)
    (hhess : ∀ y ∈ halfTube S ω, ∀ z ∈ halfTube S ω,
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → z + t • (y - z) ∈ halfTube S ω) →
      @inner ℝ _ _ (gradient f y) (y - z) ≥ f y - f z - ε / 2 * ‖y - z‖ ^ 2)
    (hε_pos : 0 < ε) (hε : ε * η ≤ a)
    (hel : 1 ≤ el) (hel2 : el ≤ 2)
    (hvar : ∀ p ∈ S, ∀ q ∈ S, ‖p - q‖ < ω → ‖G.tang p - G.tang q‖ ≤ ‖p - q‖ / τ)
    (hr : 0 ≤ r) (hbudget : r * CE el a ap th ≤ th * a * τ)
    (hdom : 84 * r ≤ ap * ω)
    (hC : ConstBounds a ap th) (hap0' : 0 < ap) (hap1 : ap ≤ 1)
    (hrad : 14500 * r ≤ τ)
    (hsmall : el * (Ke2 a ap th * r) ≤ (el - 1) * (a * τ))
    (hx₀ : x₀ ∈ halfTube S ω)
    (hL0 : basinLyap G f (a * SL) (lam a) η ρ (⟨x₀, 0⟩ : NesterovState d) 0
      ≤ Lc * r ^ 2) :
    ∀ n : ℕ,
      -- `x_n ∈ U`
      (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x ∈ halfTube S ω ∧
      -- `x'_n ∈ U`
      look f η ρ (⟨x₀, 0⟩ : NesterovState d) n ∈ halfTube S ω ∧
      -- the paper's rate, with its factor 2
      f (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x - fStar f
        ≤ 2 * (1 - (1 - th) * a) ^ n * (f x₀ - fStar f) := by
  have main := accelerated_basin G hLcL hLc hSL hSLpos hetaLc hmu hmuLc
    hth0 hth hmubar hadef ha0 ha1 hapdef hrho hS hf_diff hf_lip hbdd hQG haim
    hhess hε_pos hε hel hel2 hvar hr hbudget hdom hC hap0' hap1 hrad hsmall hx₀ hL0
  have hlam : 0 < lam a := lam_pos ha0.le ha1
  have hL0' : basinLyap G f (a * SL) (lam a) η ρ (⟨x₀, 0⟩ : NesterovState d) 0
      ≤ 2 * (f x₀ - fStar f) :=
    lyap_zero_le_two_gap G f x₀ hSL hLc hetaLc hmubar hadef hth6
      (by linarith) hmu hx₀ hQG
  have hq0 : (0:ℝ) ≤ 1 - (1 - th) * a := by nlinarith
  intro n
  refine ⟨(main n).2.1, (main n).1, ?_⟩
  calc f (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x - fStar f
      ≤ basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n := le_lyapB hlam.le
    _ ≤ (1 - (1 - th) * a) ^ n
          * basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ 0 := (main n).2.2
    _ ≤ (1 - (1 - th) * a) ^ n * (2 * (f x₀ - fStar f)) :=
        mul_le_mul_of_nonneg_left hL0' (pow_nonneg hq0 n)
    _ = 2 * (1 - (1 - th) * a) ^ n * (f x₀ - fStar f) := by ring


/-! ## The basin radius of the paper, verbatim

`basin_paper` carries three scalar hypotheses about the entry radius `r`.  At
the paper's tuning `θ = 1/2` and in the paper's regime `κ ≥ 1` (i.e. `a' ≤ 1`),
all three follow from the single reach entry

`r ≤ τ/(14500√κ) = a'·τ/14500`,

by `Basin.paper_radius`.  Here `τ` is the frame's reach parameter, and since
(R2) now holds with the constant exactly `1` at the *true* reach,
`Basin.basin_theorem` instantiates at `τ = τ₀` — no cushion.  The budget needs
only `2√2·5085 ≤ 14383 ≤ 14500`, and the constant `14500` of (3) is the round
number above it. -/

set_option maxHeartbeats 1000000 in
-- the corollary re-instantiates the whole chain; raise the budget
/-- **Theorem 1 at the frame scale, with the reach entry `τ/(14500√κ)`.**

`ap = a' = κ^{-1/2}`, `a = a'/√2`, `θ = 1/2`, and the entry condition is
`14500·r ≤ a'·τ`, which is the paper's `r ≤ τ₀/(14500√κ)` at `τ = τ₀`.
The conclusion is unchanged:

`x_n ∈ U`, `x'_n ∈ U`, and `f(x_n) - f⋆ ≤ 2(1-(1-θ)a)^n (f(x₀)-f⋆)`. -/
theorem basin_paper_radius (G : ReachFrame S τ ω)
    {f : E d → ℝ} {L : ℝ≥0} {η ρ Lc SL μ mubar ap r ε : ℝ} {x₀ : E d}
    (hLcL : Lc = (L : ℝ)) (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL)
    (hetaLc : η * Lc = 1) (hmu : 0 < μ) (hmuLc : μ ≤ Lc)
    (hmubar : mubar = (1 - 1 / 2) * μ)
    (hapdef : ap = Real.sqrt (μ * η)) (hap1 : ap ≤ 1)
    (hrho : ρ = (1 - ap / Real.sqrt 2) / (1 + ap / Real.sqrt 2))
    (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    (hbdd : BddBelow (Set.range f))
    (hQG : ∀ y ∈ halfTube S ω, 5 * μ / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f)
    (haim : ∀ y ∈ halfTube S ω,
      @inner ℝ _ _ (gradient f y) (G.nres y)
        ≥ f y - fStar f + mubar / 2 * ‖G.nres y‖ ^ 2)
    (hhess : ∀ y ∈ halfTube S ω, ∀ z ∈ halfTube S ω,
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → z + t • (y - z) ∈ halfTube S ω) →
      @inner ℝ _ _ (gradient f y) (y - z) ≥ f y - f z - ε / 2 * ‖y - z‖ ^ 2)
    (hε_pos : 0 < ε) (hε : ε * η ≤ ap / Real.sqrt 2)
    -- **the reach entry of the radius (3)**
    (hvar : ∀ p ∈ S, ∀ q ∈ S, ‖p - q‖ < ω → ‖G.tang p - G.tang q‖ ≤ ‖p - q‖ / τ)
    (hr : 0 ≤ r) (hrad : 14500 * r ≤ ap * τ)
    -- **the domain entry of the radius (3)**
    (hdomrad : 84 * r ≤ ap * ω)
    (hx₀ : x₀ ∈ halfTube S ω)
    (hL0 : basinLyap G f (ap / Real.sqrt 2 * SL) (lam (ap / Real.sqrt 2)) η ρ
      (⟨x₀, 0⟩ : NesterovState d) 0 ≤ Lc * r ^ 2) :
    ∀ n : ℕ,
      (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x ∈ halfTube S ω ∧
      look f η ρ (⟨x₀, 0⟩ : NesterovState d) n ∈ halfTube S ω ∧
      f (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x - fStar f
        ≤ 2 * (1 - (1 - 1 / 2) * (ap / Real.sqrt 2)) ^ n * (f x₀ - fStar f) := by
  have hτ : 0 < τ := G.tau_pos
  have hω : 0 < ω := G.om_pos
  have hωτ : ω ≤ τ := G.om_le
  have hη : 0 < η := by nlinarith
  have hap0 : 0 < ap := by rw [hapdef]; exact Real.sqrt_pos.mpr (by positivity)
  have hs2l : (1.41421356:ℝ) ≤ Real.sqrt 2 := lb_le_sqrt_two
  have hs2pos : (0:ℝ) < Real.sqrt 2 := by linarith
  have ha0 : 0 < ap / Real.sqrt 2 := by positivity
  have ha1 : ap / Real.sqrt 2 < 1 := by
    rw [div_lt_one hs2pos]; linarith
  -- `a = √(μ̄η)`
  have hadef : ap / Real.sqrt 2 = Real.sqrt (mubar * η) := by
    have h1 : mubar * η = (μ * η) / 2 := by rw [hmubar]; ring
    have hnn : (0:ℝ) ≤ μ * η := by positivity
    have hsq : (ap / Real.sqrt 2) ^ 2 = mubar * η := by
      rw [div_pow, hapdef, Real.sq_sqrt hnn,
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), h1]
    rw [← hsq, Real.sqrt_sq ha0.le]
  obtain ⟨hbudget, hrad', hsmall⟩ := paper_radius hap0 hap1 hτ hr hrad
  have hC : ConstBounds (ap / Real.sqrt 2) ap (1/2) :=
    ⟨le_trans (Ke_le_of_kappa hap0 hap1) (by norm_num),
      Kv_le_of_kappa hap0 hap1, Kh_le_of_kappa hap0 hap1,
      le_trans (Ke2_le_of_kappa hap0 hap1) (by norm_num)⟩
  exact basin_paper (G := G) (th := (1/2 : ℝ)) (a := ap / Real.sqrt 2)
    (el := ell)
    hLcL hLc hSL hSLpos hetaLc hmu hmuLc (by norm_num)
    (by norm_num) (by norm_num) hmubar hadef ha0 ha1 hapdef hrho hS hf_diff
    hf_lip hbdd hQG
    haim hhess hε_pos hε one_le_ell (by unfold ell; norm_num) hvar hr hbudget
    hdomrad hC hap0 hap1 hrad' hsmall hx₀ hL0


end Basin

end
