import Basin.Scheme
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Smoothness and projector arithmetic

The analytic and algebraic helpers the one-step estimate needs: the parameter
identities `rho_identity` and `lambda_rho_sq`; the quadratic upper bound
`lsmooth_qub` and the descent step `lsmooth_descent_at` for an `L`-smooth
objective; the orthogonal-projector identities `proj_orth_inner`,
`pythagorean_proj`, `inner_proj_decomp` and the two norm expansions; the scalar
inequality `flat_case_arithmetic` that closes the frozen step; and the algebra
of one iteration (`nesterovStep_v`, `nesterovStep_x`, `stepDispOfState_eq`,
`auxVarOfState_step`).

This file imports Mathlib and `Basin.Scheme` only.
-/

set_option linter.style.setOption false
set_option maxHeartbeats 400000

noncomputable section

open scoped Topology NNReal

namespace Basin

variable {d : ℕ}

/-! ## Parameter identities -/

/-- Parameter identity: (1 + a) · ρ = 1 - a when ρ = (1-a)/(1+a). -/
theorem rho_identity (a ρ : ℝ) (ha : 1 + a ≠ 0)
    (hρ : ρ = (1 - a) / (1 + a)) :
    (1 + a) * ρ = 1 - a := by
  rw [hρ, mul_div_cancel₀ _ ha]

/-- Parameter identity: λ · ρ² = (1-a)/2 when ρ = (1-a)/(1+a) and λ = (1+a)²/(2(1-a)). -/
theorem lambda_rho_sq (a ρ lam : ℝ) (ha_ne : 1 + a ≠ 0) (ha_pos : 1 - a ≠ 0)
    (hρ : ρ = (1 - a) / (1 + a))
    (hlam : lam = (1 + a) ^ 2 / (2 * (1 - a))) :
    lam * ρ ^ 2 = (1 - a) / 2 := by
  subst hρ; subst hlam; field_simp


/-! ## Quadratic upper bound and descent -/


/-- Quadratic Upper Bound (QUB) from L-smoothness: for any x, w,
    f(x + w) - f(x) ≤ ⟨∇f(x), w⟩ + L/2·‖w‖². -/
theorem lsmooth_qub {d : ℕ} (f : E d → ℝ) (L : ℝ≥0)
    {V : Set (E d)} (hV : IsOpen V)
    (hf_diff : DifferentiableOn ℝ f V)
    (hf_lip : LipschitzOnWith L (gradient f) V)
    (x w : E d)
    (hx_V : x ∈ V)
    (hseg_V : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x + t • w ∈ V) :
    f (x + w) - f x ≤
      @inner ℝ _ _ (gradient f x) w + (↑L : ℝ) / 2 * ‖w‖ ^ 2 := by
  set g := gradient f x with hg_def
  set ci := @inner ℝ _ _ g w with hci_def
  set cn := ‖w‖ ^ 2 with hcn_def
  -- Define ψ(t) = f(x + t·w) - f(x) - t·⟨g,w⟩ - (L/2)t²·‖w‖²
  set ψ : ℝ → ℝ := fun t => f (x + t • w) - f x - t * ci - (↑L : ℝ) / 2 * t ^ 2 * cn
  -- Goal: ψ 1 ≤ 0
  suffices hψle : ψ 1 ≤ 0 by
    simp only [ψ, one_smul, one_pow, mul_one] at hψle; linarith
  -- ψ(0) = 0
  have hψ0 : ψ 0 = 0 := by
    simp only [zero_smul, add_zero, sub_self, zero_mul,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, ψ]
  -- HasDerivAt for the affine path
  have hpath_da : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • w) w t := by
    intro t
    have h := (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const w)
    simp only [zero_add, one_smul] at h; exact h
  -- HasDerivAt for f ∘ path via chain rule
  have hfp_da : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      HasDerivAt (fun s => f (x + s • w)) (fderiv ℝ f (x + t • w) w) t := by
    intro t ht
    have hmem := hseg_V t ht.1 ht.2
    exact (hf_diff _ hmem).differentiableAt (hV.mem_nhds hmem) |>.hasFDerivAt.comp_hasDerivAt
      t (hpath_da t)
  -- HasDerivAt for ψ
  have hψ_da : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      HasDerivAt ψ (fderiv ℝ f (x + t • w) w - ci - (↑L : ℝ) * t * cn) t := by
    intro t ht
    have h1 := hfp_da t ht
    have h2 : HasDerivAt (fun _ : ℝ => f x) 0 t := hasDerivAt_const t (f x)
    have h3 : HasDerivAt (fun s : ℝ => s * ci) ci t := by
      have := (hasDerivAt_id t).mul_const ci; simp only [one_mul] at this; exact this
    have h4 : HasDerivAt (fun s : ℝ => (↑L : ℝ) / 2 * s ^ 2 * cn)
        ((↑L : ℝ) * t * cn) t := by
      have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        have h := hasDerivAt_pow 2 t
        norm_num at h; exact h
      have h := ((hasDerivAt_const t ((↑L : ℝ) / 2)).mul hpow).mul_const cn
      simp only [zero_mul, zero_add] at h; convert h using 1; ring
    have h_comb := ((h1.sub h2).sub h3).sub h4
    simp only [sub_zero] at h_comb; convert h_comb using 1
  -- ψ continuous on [0,1]
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := by
    intro t ht
    exact (hψ_da t ht).continuousAt.continuousWithinAt
  -- ψ differentiable on interior [0,1]
  have hψ_diff : DifferentiableOn ℝ ψ (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]; intro t ht
    exact (hψ_da t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  -- Key: deriv ψ t ≤ 0 on (0,1)
  have hψ'_le : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), deriv ψ t ≤ 0 := by
    intro t ht; rw [interior_Icc] at ht
    rw [(hψ_da t (Set.Ioo_subset_Icc_self ht)).deriv]
    -- Convert fderiv to inner product
    have hfd : fderiv ℝ f (x + t • w) w =
        @inner ℝ _ _ (gradient f (x + t • w)) w :=
      (inner_gradient_left (𝕜 := ℝ)).symm
    -- Cauchy-Schwarz
    have hCS := real_inner_le_norm (gradient f (x + t • w) - gradient f x) w
    -- inner_sub_left
    have hsub : @inner ℝ _ _ (gradient f (x + t • w) - gradient f x) w =
        @inner ℝ _ _ (gradient f (x + t • w)) w -
        @inner ℝ _ _ (gradient f x) w := inner_sub_left _ _ _
    -- Lipschitz bound (with membership proofs)
    have ht_seg := hseg_V t ht.1.le ht.2.le
    have hLip := hf_lip.dist_le_mul (x + t • w) ht_seg x hx_V
    rw [dist_eq_norm, dist_eq_norm,
      show (x + t • w) - x = t • w from by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hLip
    -- Combined bound: ⟨diff, w⟩ ≤ L * t * ‖w‖²
    have hbd : @inner ℝ _ _ (gradient f (x + t • w) - gradient f x) w ≤
        (↑L : ℝ) * t * cn := by
      calc @inner ℝ _ _ (gradient f (x + t • w) - gradient f x) w
          ≤ ‖gradient f (x + t • w) - gradient f x‖ * ‖w‖ := hCS
        _ ≤ (↑L : ℝ) * (t * ‖w‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right hLip (norm_nonneg _)
        _ = (↑L : ℝ) * t * cn := by simp only [cn]; ring
    -- Conclude: the deriv ≤ 0
    rw [hfd]; linarith [hsub, hbd]
  -- Apply antitoneOn_of_deriv_nonpos
  have hψ_anti : AntitoneOn ψ (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hψ_cont hψ_diff hψ'_le
  have h_le := hψ_anti (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  linarith [hψ0]

-- Descent lemma involves segment + Lipschitz elaboration

/-- L-smooth descent: f(x - η·∇f(x)) ≤ f(x) - (η/2)·‖∇f(x)‖² when η = 1/L
    and the gradient of f is L-Lipschitz. Combines the quadratic upper bound
    from L-smoothness with the arithmetic simplification (descent_lemma). -/
theorem lsmooth_descent_at {d : ℕ} (f : E d → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ))
    {V : Set (E d)} (hV : IsOpen V)
    (hf_diff : DifferentiableOn ℝ f V)
    (hf_lip : LipschitzOnWith L (gradient f) V)
    (x : E d) (hx_V : x ∈ V)
    (hseg_V : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x + t • (-(((1 : ℝ) / (L : ℝ)) • gradient f x)) ∈ V)
    (η : ℝ) (hη : η = 1 / (L : ℝ)) :
    f (x - η • gradient f x) ≤ f x - η / 2 * ‖gradient f x‖ ^ 2 := by
  -- Use the standalone QUB lemma
  have h_upper : f (x - η • gradient f x) ≤
      f x - η * ‖gradient f x‖ ^ 2 +
      (↑L : ℝ) / 2 * η ^ 2 * ‖gradient f x‖ ^ 2 := by
    set g := gradient f x
    set nw : E d := -(η • g)
    have hinner : @inner ℝ _ _ g nw = -(η * ‖g‖ ^ 2) := by
      simp only [nw, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm_sq : ‖nw‖ ^ 2 = η ^ 2 * ‖g‖ ^ 2 := by
      rw [show nw = -(η • g) from rfl, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hxnw : x - η • g = x + nw := by simp only [sub_eq_add_neg, show nw = -(η • g) from rfl]
    rw [hxnw]
    have h_qub := lsmooth_qub f L hV hf_diff hf_lip x nw hx_V (by
      intro t ht0 ht1
      have : nw = -(η • gradient f x) := rfl
      rw [this, hη]
      exact hseg_V t ht0 ht1)
    rw [hinner, hnorm_sq] at h_qub; linarith
  -- Arithmetic: with η = 1/L, (L/2)η² = η/2
  have key : (↑L : ℝ) / 2 * η ^ 2 = η / 2 := by
    rw [hη]; field_simp [ne_of_gt hL]
  calc f (x - η • gradient f x)
      ≤ f x - η * ‖gradient f x‖ ^ 2 +
        (↑L : ℝ) / 2 * η ^ 2 * ‖gradient f x‖ ^ 2 := h_upper
    _ = f x - η * ‖gradient f x‖ ^ 2 +
        η / 2 * ‖gradient f x‖ ^ 2 := by rw [key]
    _ = f x - η / 2 * ‖gradient f x‖ ^ 2 := by ring


/-! ## Projector algebra -/



theorem proj_orth_inner (P : E d →L[ℝ] E d)
    (hP_self_adj : ∀ x y : E d, @inner ℝ _ _ (P x) y = @inner ℝ _ _ x (P y))
    (hP_idem : ∀ x : E d, P (P x) = P x) (v : E d) :
    @inner ℝ _ _ (P v) (v - P v) = (0 : ℝ) := by
  rw [hP_self_adj]
  have : P (v - P v) = P v - P (P v) := map_sub P v (P v)
  rw [this, hP_idem, sub_self, inner_zero_right]

/-! ## Pythagorean decomposition -/

theorem pythagorean_proj (P : E d →L[ℝ] E d)
    (hP_self_adj : ∀ x y : E d, @inner ℝ _ _ (P x) y = @inner ℝ _ _ x (P y))
    (hP_idem : ∀ x : E d, P (P x) = P x) (v : E d) :
    ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 := by
  have h : P v + (v - P v) = v := by abel
  have horth := proj_orth_inner P hP_self_adj hP_idem v
  calc ‖v‖ ^ 2 = ‖P v + (v - P v)‖ ^ 2 := by rw [h]
    _ = ‖P v‖ ^ 2 + 2 * @inner ℝ _ _ (P v) (v - P v) + ‖v - P v‖ ^ 2 :=
        norm_add_sq_real _ _
    _ = ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 := by rw [horth, mul_zero, add_zero]

theorem inner_proj_decomp (P : E d →L[ℝ] E d)
    (hP_self_adj : ∀ x y : E d, @inner ℝ _ _ (P x) y = @inner ℝ _ _ x (P y))
    (hP_idem : ∀ x : E d, P (P x) = P x)
    (g v : E d) :
    @inner ℝ _ _ g v =
      @inner ℝ _ _ (P g) (P v) + @inner ℝ _ _ (g - P g) (v - P v) := by
  have h_expand : @inner ℝ _ _ (g - P g) (v - P v) =
      @inner ℝ _ _ g v - @inner ℝ _ _ g (P v) -
      @inner ℝ _ _ (P g) v + @inner ℝ _ _ (P g) (P v) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have h_sa : @inner ℝ _ _ (P g) v = @inner ℝ _ _ g (P v) :=
    hP_self_adj g v
  have h_idem : @inner ℝ _ _ (P g) (P v) = @inner ℝ _ _ g (P v) := by
    rw [hP_self_adj g (P v), hP_idem]
  linarith [h_expand, h_sa, h_idem]

theorem norm_three_term_sq (b en ppg : E d) (c1 c2 c3 : ℝ)
    (hc2_nn : 0 ≤ c2) (hc3_nn : 0 ≤ c3) :
    ‖c1 • b + Real.sqrt c2 • en - Real.sqrt c3 • ppg‖ ^ 2 =
      c1 ^ 2 * ‖b‖ ^ 2 + c2 * ‖en‖ ^ 2 + c3 * ‖ppg‖ ^ 2
      + 2 * c1 * Real.sqrt c2 * @inner ℝ _ _ b en
      - 2 * c1 * Real.sqrt c3 * @inner ℝ _ _ b ppg
      - 2 * Real.sqrt c2 * Real.sqrt c3 * @inner ℝ _ _ en ppg := by
  have hsub : c1 • b + Real.sqrt c2 • en - Real.sqrt c3 • ppg =
    (c1 • b + Real.sqrt c2 • en) + (-(Real.sqrt c3 • ppg)) := by abel
  rw [hsub, norm_add_sq_real, norm_add_sq_real (c1 • b)]
  simp only [norm_smul, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg c2), abs_of_nonneg (Real.sqrt_nonneg c3),
    inner_add_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right,
    mul_pow, sq_abs, Real.sq_sqrt hc2_nn, Real.sq_sqrt hc3_nn]
  ring

/-! ## Norm of un = b + √μ'•en -/

theorem norm_two_term_sq (b en : E d) (c : ℝ) (hc : 0 ≤ c) :
    ‖b + Real.sqrt c • en‖ ^ 2 =
      ‖b‖ ^ 2 + c * ‖en‖ ^ 2 + 2 * Real.sqrt c * @inner ℝ _ _ b en := by
  rw [norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg c),
    real_inner_smul_right, mul_pow, Real.sq_sqrt hc]
  ring

/-! ## Segment-based combined bound -/


/-! ## The flat-case arithmetic core -/


/-- The main arithmetic assembly for the flat-case Lyapunov contraction.

Parameters represent extracted real values from the geometric proof:
  • a = √(μ·η), the contraction rate
  • Fn, Fn1 = function gaps at steps n, n+1
  • Fnprime = function gap at lookahead point x'_n
  • PVsq, PperpVsq = ‖P v‖², ‖P⊥ v‖²
  • PGsq, PperpGsq = ‖P g‖², ‖P⊥ g‖²
  • Esq = ‖e_n‖²
  • Various inner products

Hypotheses whose names begin with `_` are *not used* in the proof.  They are
carried so that the statement reads as the geometric step it abstracts (the
links `√μ·√η = a`, `√μ² = μ`, `√η² = η` among them); the `linarith`/`nlinarith`
certificate below needs only the ones without the underscore.
-/
theorem flat_case_arithmetic
    -- Rate parameter
    (a : ℝ) (ha_pos : 0 < a) (ha_lt1 : a < 1)
    -- Physical parameters
    (η μ sqrtμ sqrtη : ℝ)
    (hη_pos : 0 < η) (_hμ_pos : 0 < μ)
    (_hsqrtμ_nn : 0 ≤ sqrtμ) (_hsqrtη_nn : 0 ≤ sqrtη)
    (_hsqrtμ_sq : sqrtμ ^ 2 = μ) (_hsqrtη_sq : sqrtη ^ 2 = η)
    (_h_prod : sqrtμ * sqrtη = a)
    -- Curvature parameter
    (εη : ℝ) (hεη_nn : 0 ≤ εη) (hεη_le : εη ≤ a)
    -- Function gap values
    (Fn Fn1 Fnprime : ℝ)
    (_hFn_nn : 0 ≤ Fn) (_hFn1_nn : 0 ≤ Fn1) (_hFnp_nn : 0 ≤ Fnprime)
    -- Squared norms (all ≥ 0)
    (PVsq PperpVsq PGsq PperpGsq Esq : ℝ)
    (hPVsq_nn : 0 ≤ PVsq) (hPperpVsq_nn : 0 ≤ PperpVsq)
    (hPGsq_nn : 0 ≤ PGsq) (_hPperpGsq_nn : 0 ≤ PperpGsq)
    (_hEsq_nn : 0 ≤ Esq)
    -- Inner products (signed, no nonnegativity)
    (ip_PperpG_en ip_PG_PV ip_PperpG_PperpV ip_PperpV_en : ℝ)
    -- Projector-freezing error: |⟨g, Pe⟩| (zero when P kills normals exactly)
    (proj_error : ℝ) (_hproj_nn : 0 ≤ proj_error)
    -- KEY BOUNDS:
    -- 1. Descent (from L-smoothness): f(x_{n+1}) ≤ f(x'_n) − η/2·‖g‖²
    (h_descent : Fn1 ≤ Fnprime - η / 2 * (PGsq + PperpGsq))
    -- 2. Segment estimate (√η·⟨g,v⟩ ≥ f(x'n)−f(xn) − εη/2·‖v‖²)
    (h_segment : sqrtη * (ip_PG_PV + ip_PperpG_PperpV) ≥
        Fnprime - Fn - εη / 2 * (PVsq + PperpVsq))
    -- 3. Aiming inequality (⟨P⊥g, en⟩ ≥ f(x'n)−f* + μ/2·‖en‖² − proj_error)
    (h_aiming : ip_PperpG_en ≥ Fnprime + μ / 2 * Esq - proj_error)
    -- NORM IDENTITIES:
    -- wn_sq = ‖(1-a)·P⊥v + √μ·en − √η·P⊥g‖²
    (wn_sq : ℝ)
    (hwn_sq : wn_sq = (1 - a) ^ 2 * PperpVsq + μ * Esq + η * PperpGsq
        + 2 * (1 - a) * sqrtμ * ip_PperpV_en
        - 2 * (1 - a) * sqrtη * ip_PperpG_PperpV
        - 2 * a * ip_PperpG_en)
    -- Un = ‖P⊥v + √μ·en‖²
    (Un : ℝ)
    (hUn : Un = PperpVsq + 2 * sqrtμ * ip_PperpV_en + μ * Esq)
    -- Tn1 = (1-a)/2·‖Pv − √η·Pg‖²
    (Tn1 : ℝ)
    (hTn1 : Tn1 = (1 - a) / 2 * PVsq - (1 - a) * sqrtη * ip_PG_PV +
        (1 - a) * η / 2 * PGsq)
    -- Tn = (1+a)²/(2(1-a))·‖Pv‖²
    (Tn : ℝ)
    (hTn : Tn = (1 + a) ^ 2 / (2 * (1 - a)) * PVsq)
    :
    Fn1 + wn_sq / 2 + Tn1 ≤ (1 - a) * (Fn + Un / 2 + Tn) + a * proj_error := by
  -- Positivity of 1-a
  have h1a : (0 : ℝ) < 1 - a := by linarith
  -- Clear the division in Tn: 2·(1-a)·Tn = (1+a)²·PVsq
  have hTn' : 2 * (1 - a) * Tn = (1 + a) ^ 2 * PVsq := by
    rw [hTn]; field_simp
  -- Substitute norm identities to eliminate wn_sq, Un, Tn1
  subst hwn_sq; subst hUn; subst hTn1
  -- Scale segment estimate by (1-a) > 0
  have h_seg_sc : (1 - a) * (sqrtη * (ip_PG_PV + ip_PperpG_PperpV)) ≥
      (1 - a) * (Fnprime - Fn - εη / 2 * (PVsq + PperpVsq)) :=
    mul_le_mul_of_nonneg_left h_segment (le_of_lt h1a)
  -- Scale aiming by a > 0: a·ip_PperpG_en ≥ a·(Fnprime + μ/2·Esq − proj_error)
  have h_aim_sc : a * ip_PperpG_en ≥ a * Fnprime + a * (μ / 2) * Esq - a * proj_error := by
    have := mul_le_mul_of_nonneg_left h_aiming (le_of_lt ha_pos)
    nlinarith
  -- Coefficient of PperpVsq: (1-a)·(a − εη)·PperpVsq ≥ 0
  have hc_ppv : (1 - a) * (a - εη) * PperpVsq ≥ 0 := by
    apply mul_nonneg _ hPperpVsq_nn
    apply mul_nonneg <;> linarith
  -- Coefficient of PVsq: (3a + a² − (1-a)·εη)·PVsq ≥ 0
  have hc_pv : (3 * a + a ^ 2 - (1 - a) * εη) * PVsq ≥ 0 := by
    apply mul_nonneg _ hPVsq_nn; nlinarith [sq_nonneg a]
  -- Coefficient of PGsq: a·η·PGsq ≥ 0
  have hc_pg : a * η * PGsq ≥ 0 := by
    apply mul_nonneg _ hPGsq_nn
    apply mul_nonneg <;> linarith
  -- Main closure: combine all bounds and coefficient signs
  nlinarith [hTn', h_descent, h_seg_sc, h_aim_sc, hc_ppv, hc_pv, hc_pg]


/-! ## Descent with aiming -/


/-- Function-value bound from descent + strong aiming.

    Given:
    - Descent:  F1 ≤ F' - (η/2)·G²
    - Aiming:   A ≥ F' + (μ'/2)·E²
    where A = ⟨g_n, e_n⟩, G² = ‖g_n‖², E² = ‖e_n‖²,
    F' = f(x'_n) - f*, F1 = f(x_{n+1}) - f*.

    Then: F1 ≤ A - (μ'/2)·E² - (η/2)·G².
    The aiming inequality provides a tighter bound on A than Cauchy-Schwarz. -/
theorem function_descent_with_aiming
    (F1 F' A : ℝ) (G_sq E_sq η μ' : ℝ)
    (h_desc : F1 ≤ F' - η / 2 * G_sq)
    (h_aim : A ≥ F' + μ' / 2 * E_sq) :
    F1 ≤ A - μ' / 2 * E_sq - η / 2 * G_sq := by
  linarith


/-! ## Auxiliary-variable recursion -/


private theorem nesterovStep_v (f : E d → ℝ) (η ρ : ℝ) (s : NesterovState d) :
    (nesterovStep f η ρ s).v = ρ • (s.v - Real.sqrt η • gradient f (s.lookahead η)) := by
  simp [nesterovStep]

-- Helper: the position of a stepped state
private theorem nesterovStep_x (f : E d → ℝ) (η ρ : ℝ) (s : NesterovState d) :
    (nesterovStep f η ρ s).x = s.lookahead η - η • gradient f (s.lookahead η) := by
  simp [nesterovStep]

/-- Step displacement formula: h = ρ·√η·v - (1+ρ)·η·g -/
theorem stepDispOfState_eq (f : E d → ℝ) (η ρ : ℝ) (s : NesterovState d)
    (hη_pos : 0 < η) :
    stepDispOfState f η ρ s =
    ρ • Real.sqrt η • s.v - (1 + ρ) • η • gradient f (s.lookahead η) := by
  have hsq : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt (le_of_lt hη_pos)
  simp only [stepDispOfState, NesterovState.lookahead, nesterovStep_x, nesterovStep_v]
  have : Real.sqrt η • (ρ • (s.v - Real.sqrt η • gradient f (s.lookahead η))) =
      ρ • (Real.sqrt η • s.v - η • gradient f (s.lookahead η)) := by
    rw [smul_comm, smul_sub, ← mul_smul, hsq]
  simp only [NesterovState.lookahead] at this ⊢
  rw [this]; module

/-- One-step auxVar recursion for arbitrary states. -/
theorem auxVarOfState_step (P : E d →L[ℝ] E d) (μ' η ρ : ℝ) (π : E d → E d)
    (f : E d → ℝ) (s : NesterovState d)
    (hρ : ρ = (1 - Real.sqrt (μ' * η)) / (1 + Real.sqrt (μ' * η)))
    (ha_pos : 0 < Real.sqrt (μ' * η))
    (hη_pos : 0 < η)
    (hμ_pos : 0 < μ') :
    let gn := gradient f (s.lookahead η)
    let en := normalDispOfState π η s
    let ξn := curvatureErrorOfState (↑P) π f η ρ s
    let a := Real.sqrt (μ' * η)
    auxVarOfState P μ' π η (nesterovStep f η ρ s) =
    ((1 - a) • (s.v - P s.v) + Real.sqrt μ' • en -
     Real.sqrt η • (gn - P gn)) + Real.sqrt μ' • ξn := by
  simp only
  -- Key scalar identities
  have hsq : Real.sqrt η * Real.sqrt η = η :=
    Real.mul_self_sqrt (le_of_lt hη_pos)
  have h1a : (0 : ℝ) < 1 + Real.sqrt (μ' * η) := by linarith
  have h_rho_id : (1 + Real.sqrt (μ' * η)) * ρ = 1 - Real.sqrt (μ' * η) :=
    rho_identity (Real.sqrt (μ' * η)) ρ h1a.ne' hρ
  have h_sqrt_prod : Real.sqrt μ' * Real.sqrt η = Real.sqrt (μ' * η) := by
    rw [← Real.sqrt_mul (le_of_lt hμ_pos)]
  -- Abbreviations
  set a := Real.sqrt (μ' * η) with ha_def
  set gn := gradient f (s.lookahead η)
  set en := normalDispOfState π η s
  -- Fact A: velocity of nesterovStep unfolds to ρ·(v - √η·g)
  have hA : auxVarOfState P μ' π η (nesterovStep f η ρ s) =
      ρ • ((s.v - P s.v) - Real.sqrt η • (gn - P gn)) +
      Real.sqrt μ' • normalDispOfState π η (nesterovStep f η ρ s) := by
    unfold auxVarOfState
    rw [nesterovStep_v]
    rw [show (ρ • (s.v - Real.sqrt η • gn) - P (ρ • (s.v - Real.sqrt η • gn))) =
        ρ • ((s.v - P s.v) - Real.sqrt η • (gn - P gn)) from by
      rw [map_smul, map_sub, map_smul]; module]
  -- Fact B: normalDispOfState at s' = en + (h - Ph) + ξ
  have hB : normalDispOfState π η (nesterovStep f η ρ s) =
      en + (stepDispOfState f η ρ s - P (stepDispOfState f η ρ s)) +
      curvatureErrorOfState (↑P) π f η ρ s := by
    -- Unfold en and curvatureErrorOfState for consistent atoms
    change normalDispOfState π η (nesterovStep f η ρ s) =
      normalDispOfState π η s +
      (stepDispOfState f η ρ s - P (stepDispOfState f η ρ s)) +
      curvatureErrorOfState (↑P) π f η ρ s
    simp only [curvatureErrorOfState, stepDispOfState]
    abel
  -- Fact C: h - Ph = ρ·√η·P⊥v - (1+ρ)·η·P⊥g
  have hC : stepDispOfState f η ρ s - P (stepDispOfState f η ρ s) =
      ρ • Real.sqrt η • (s.v - P s.v) -
      (1 + ρ) • η • (gn - P gn) := by
    rw [stepDispOfState_eq f η ρ s hη_pos,
      map_sub, map_smul, map_smul, map_smul, map_smul]; module
  -- Combine
  rw [hA, hB, hC]
  set pv := s.v - P s.v
  set pg := gn - P gn
  set ξ := curvatureErrorOfState (↑P) π f η ρ s
  -- Distribute ρ • (pv - √η • pg) = ρ • pv - (ρ * √η) • pg
  rw [show ρ • (pv - Real.sqrt η • pg) = ρ • pv - (ρ * Real.sqrt η) • pg from by
    rw [smul_sub, smul_smul]]
  -- Distribute √μ' • (en + (ρ • √η • pv - (1+ρ) • η • pg) + ξ)
  rw [smul_add, smul_add]
  -- Distribute √μ' • (ρ • √η • pv - (1+ρ) • η • pg)
  rw [show Real.sqrt μ' • (ρ • Real.sqrt η • pv - (1 + ρ) • η • pg) =
      (Real.sqrt μ' * ρ * Real.sqrt η) • pv - (Real.sqrt μ' * (1 + ρ) * η) • pg from by
    rw [smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]]
  -- Coefficient check: ρ + √μ'·ρ·√η = 1-a
  have hpv_coeff : ρ + Real.sqrt μ' * ρ * Real.sqrt η = 1 - a := by
    have : Real.sqrt μ' * ρ * Real.sqrt η = ρ * a := by
      have := h_sqrt_prod; nlinarith
    linarith [h_rho_id]
  -- Coefficient check: ρ·√η + √μ'·(1+ρ)·η = √η
  have hpg_coeff : ρ * Real.sqrt η + Real.sqrt μ' * (1 + ρ) * η = Real.sqrt η := by
    have hcoeff : ρ + (1 + ρ) * a = 1 := by nlinarith [h_rho_id]
    have h_prod : Real.sqrt μ' * (1 + ρ) * η = (1 + ρ) * a * Real.sqrt η := by
      conv_lhs => rw [show η = Real.sqrt η * Real.sqrt η from hsq.symm]
      rw [show Real.sqrt μ' * (1 + ρ) * (Real.sqrt η * Real.sqrt η) =
          (1 + ρ) * (Real.sqrt μ' * Real.sqrt η) * Real.sqrt η from by ring,
        h_sqrt_prod]
    rw [h_prod, show ρ * Real.sqrt η + (1 + ρ) * a * Real.sqrt η =
        (ρ + (1 + ρ) * a) * Real.sqrt η from by ring, hcoeff, one_mul]
  -- Collect pv and pg coefficients
  rw [show ρ • pv - (ρ * Real.sqrt η) • pg +
      (Real.sqrt μ' • en + ((Real.sqrt μ' * ρ * Real.sqrt η) • pv -
      (Real.sqrt μ' * (1 + ρ) * η) • pg) + Real.sqrt μ' • ξ) =
      (ρ • pv + (Real.sqrt μ' * ρ * Real.sqrt η) • pv) + Real.sqrt μ' • en -
      ((ρ * Real.sqrt η) • pg + (Real.sqrt μ' * (1 + ρ) * η) • pg) +
      Real.sqrt μ' • ξ from by abel,
    ← add_smul, ← add_smul, hpv_coeff, hpg_coeff]

end Basin

end
