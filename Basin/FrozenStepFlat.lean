import Basin.Scheme
import Basin.GWArith

/-!
# Frozen-projector flat step (hoisted)

This file hoists the `h_flat` sub-proof out of the contraction proof into a
standalone, per-step theorem.

The point of the hoist: the argument only ever touches the projector `P`
through self-adjointness and idempotence.  It mentions no base point,
no neighbourhood, no `fderiv`, no argmin set.  Hence it can be applied at
each step with a *moving* projector.

Every ambient fact used inside the original block has become an explicit
hypothesis binder:

* `h_descent`  — one-step descent from `L`-smoothness at the lookahead point;
* `h_aim`      — strong aiming at the lookahead point;
* `h_seg`      — the segment (Hessian lower bound) estimate between `x` and `x'`;
* `hgap_nn`, `hgap'_nn`, `hgap1_nn` — nonnegativity of the three function gaps.
-/

noncomputable section

open scoped Topology NNReal

namespace Basin

set_option linter.style.setOption false
set_option maxHeartbeats 800000

/-- **Frozen-projector flat step.**

One-step flat-case Lyapunov estimate for an arbitrary `NesterovState` and an
arbitrary self-adjoint idempotent continuous linear map `P`.

Writing `a = √(μ'η)`, `λ = (1+a)²/(2(1-a))`, `ξₙ` for the curvature error and
`wₙ = uₙ₊₁ − √μ'·ξₙ`, the conclusion is

  (f(xₙ₊₁) − f⋆) + ‖wₙ‖²/2 + λ‖P vₙ₊₁‖²
      ≤ (1 − a)·L(sₙ) + a·|⟨gₙ, P eₙ⟩| .

The last term is the projector-freezing error; it is the only place where the
"frozen" projector `P` fails to be the exact tangent projector. -/
theorem frozen_step_flat {d : ℕ}
    (f : E d → ℝ) (π : E d → E d) (P : E d →L[ℝ] E d)
    (μ' η ρ ε a : ℝ)
    (hμ' : 0 < μ') (hη_pos : 0 < η) (ha : a = Real.sqrt (μ' * η))
    (ha_pos : 0 < a) (ha_lt1 : a < 1)
    (hρ : ρ = (1 - a) / (1 + a))
    (hε_pos : 0 < ε) (hε_bound : ε * η ≤ a)
    (hP_self_adj : ∀ x y : E d, @inner ℝ _ _ (P x) y = @inner ℝ _ _ x (P y))
    (hP_idem : ∀ x : E d, P (P x) = P x)
    (s : NesterovState d)
    -- Descent at the lookahead point (from L-smoothness)
    (h_descent : f (nesterovStep f η ρ s).x ≤
        f (s.lookahead η) - η / 2 * ‖gradient f (s.lookahead η)‖ ^ 2)
    -- Strong aiming at the lookahead point
    (h_aim : @inner ℝ _ _ (gradient f (s.lookahead η))
          (s.lookahead η - π (s.lookahead η)) ≥
        f (s.lookahead η) - fStar f +
          μ' / 2 * ‖s.lookahead η - π (s.lookahead η)‖ ^ 2)
    -- Segment estimate between xₙ and the lookahead point
    (h_seg : @inner ℝ _ _ (gradient f (s.lookahead η)) (s.lookahead η - s.x) ≥
        f (s.lookahead η) - f s.x - ε / 2 * ‖s.lookahead η - s.x‖ ^ 2)
    -- Nonnegativity of the three function gaps
    (hgap_nn : 0 ≤ f s.x - fStar f)
    (hgap'_nn : 0 ≤ f (s.lookahead η) - fStar f)
    (hgap1_nn : 0 ≤ f (nesterovStep f η ρ s).x - fStar f) :
    (f (nesterovStep f η ρ s).x - fStar f) +
        ‖auxVarOfState P μ' π η (nesterovStep f η ρ s) -
          Real.sqrt μ' • curvatureErrorOfState (↑P) π f η ρ s‖ ^ 2 / 2 +
        (1 + a) ^ 2 / (2 * (1 - a)) * ‖P (nesterovStep f η ρ s).v‖ ^ 2 ≤
      (1 - a) * lyapunovOfState P μ' π f η s +
        a * |@inner ℝ _ _ (gradient f (s.lookahead η))
              (P (s.lookahead η - π (s.lookahead η)))| := by
  subst ha
  -- ═══ Abbreviations (mirroring the ambient `let`/`set` of the caller) ═══
  set a := Real.sqrt (μ' * η) with ha_def
  set x'n := s.lookahead η with hx'n_def
  set sn1 := nesterovStep f η ρ s with hsn1_def
  set gn := gradient f x'n with hgn_def
  set en := x'n - π x'n with hen_def
  set un := auxVarOfState P μ' π η s with hun_def
  set un1 := auxVarOfState P μ' π η sn1 with hun1_def
  set ξn := curvatureErrorOfState (↑P) π f η ρ s with hξn_def
  set wn := un1 - Real.sqrt μ' • ξn with hwn_def
  set lam := (1 + a) ^ 2 / (2 * (1 - a)) with hlam_def
  set Fn := f s.x - fStar f with hFn_def
  set Fn1 := f sn1.x - fStar f with hFn1_def
  set Fnprime := f x'n - fStar f with hFnprime_def
  set Un := ‖un‖ ^ 2 with hUn_def
  set Tn := lam * ‖P s.v‖ ^ 2 with hTn_def
  set Tn1 := lam * ‖P sn1.v‖ ^ 2 with hTn1_def
  -- ═══ Scalar positivity facts ═══
  have h1a_pos : (0 : ℝ) < 1 + a := by linarith
  have h1a_ne : (1 + a : ℝ) ≠ 0 := ne_of_gt h1a_pos
  have h1ma_pos : (0 : ℝ) < 1 - a := by linarith
  have h1ma_ne : (1 - a : ℝ) ≠ 0 := ne_of_gt h1ma_pos
  have hρ_pos : 0 < ρ := by rw [hρ]; exact div_pos h1ma_pos h1a_pos
  have hlam_pos : (0 : ℝ) < lam := by
    rw [hlam_def]; exact div_pos (pow_pos h1a_pos 2) (by linarith)
  -- ═══ Lyapunov decomposition ═══
  have hLn_eq : lyapunovOfState P μ' π f η s = Fn + Un / 2 + Tn := by
    unfold lyapunovOfState; rfl
  rw [hLn_eq]
  -- ═══ Tangential velocity identity ═══
  have hPv1 : P sn1.v = ρ • (P s.v - Real.sqrt η • P gn) := by
    change P (ρ • (s.v - Real.sqrt η • gn)) = ρ • (P s.v - Real.sqrt η • P gn)
    rw [map_smul, map_sub, map_smul]
  have hTn1_eq : lam * ‖P sn1.v‖ ^ 2 =
      (1 - a) / 2 * ‖P s.v - Real.sqrt η • P gn‖ ^ 2 := by
    rw [hlam_def, hPv1, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, mul_pow,
      ← mul_assoc]
    congr 1
    exact lambda_rho_sq a ρ _ h1a_ne h1ma_ne hρ rfl
  have hTn1_val : Tn1 = (1 - a) / 2 * ‖P s.v - Real.sqrt η • P gn‖ ^ 2 := by
    rw [hTn1_def]; exact hTn1_eq
  have h_expand : ‖P s.v - Real.sqrt η • P gn‖ ^ 2 =
      ‖P s.v‖ ^ 2 - 2 * @inner ℝ _ _ (P s.v) (Real.sqrt η • P gn) +
      ‖Real.sqrt η • P gn‖ ^ 2 := by rw [norm_sub_sq_real]
  have h_inner : @inner ℝ _ _ (P s.v) (Real.sqrt η • P gn) =
      Real.sqrt η * @inner ℝ _ _ (P s.v) (P gn) := by rw [inner_smul_right]
  have h_norm_smul : ‖Real.sqrt η • P gn‖ ^ 2 = η * ‖P gn‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (le_of_lt hη_pos)]
  -- ═══ Function-value bound from descent + aiming ═══
  have h_f_upper : Fn1 ≤ Fnprime - η / 2 * ‖gn‖ ^ 2 := by
    rw [hFn1_def, hFnprime_def]; linarith [h_descent]
  have hFn'_bound : Fn1 ≤
      @inner ℝ _ _ gn en - μ' / 2 * ‖en‖ ^ 2 - η / 2 * ‖gn‖ ^ 2 :=
    function_descent_with_aiming _ _ _ _ _ _ _ h_f_upper h_aim
  -- ═══ A: wn decomposition via the auxVar recursion ═══
  have hwn_eq : (wn : E d) = (1 - a) • (s.v - P s.v) +
      Real.sqrt μ' • en - Real.sqrt η • (gn - P gn) := by
    change un1 - Real.sqrt μ' • ξn = _
    have h_av := auxVarOfState_step P μ' η ρ π f s hρ ha_pos hη_pos hμ'
    have hu1 : (un1 : E d) = ((1 - a) • (s.v - P s.v) + Real.sqrt μ' • en -
        Real.sqrt η • (gn - P gn)) + Real.sqrt μ' • ξn := by
      change auxVarOfState P μ' π η (nesterovStep f η ρ s) = _; exact h_av
    rw [hu1]; abel
  -- ═══ B: Projector-freezing decomposition ═══
  have h_ipGE_decomp : @inner ℝ _ _ gn en =
      @inner ℝ _ _ (gn - P gn) en + @inner ℝ _ _ gn (P en) := by
    have hsplit : gn = (gn - P gn) + P gn := by abel
    conv_lhs => rw [hsplit]
    rw [inner_add_left, hP_self_adj gn en]
  have hG_pyth := pythagorean_proj P hP_self_adj hP_idem gn
  have hV_pyth := pythagorean_proj P hP_self_adj hP_idem s.v
  have h_ip_decomp := inner_proj_decomp P hP_self_adj hP_idem gn s.v
  -- ═══ C: hFn'_bound stated with `en` ═══
  have hFn1_le : Fn1 ≤
      @inner ℝ _ _ gn en - μ' / 2 * ‖en‖ ^ 2 - η / 2 * ‖gn‖ ^ 2 := hFn'_bound
  -- ═══ D: Norm expansions ═══
  have h_wn_sq : ‖wn‖ ^ 2 =
      (1 - a) ^ 2 * ‖s.v - P s.v‖ ^ 2 + μ' * ‖en‖ ^ 2 +
      η * ‖gn - P gn‖ ^ 2 +
      2 * (1 - a) * Real.sqrt μ' * @inner ℝ _ _ (s.v - P s.v) en -
      2 * (1 - a) * Real.sqrt η * @inner ℝ _ _ (s.v - P s.v) (gn - P gn) -
      2 * Real.sqrt μ' * Real.sqrt η * @inner ℝ _ _ en (gn - P gn) := by
    rw [hwn_eq]
    exact norm_three_term_sq _ _ _ _ _ _ (le_of_lt hμ') (le_of_lt hη_pos)
  have h_un_eq : Un = ‖s.v - P s.v‖ ^ 2 + μ' * ‖en‖ ^ 2 +
      2 * Real.sqrt μ' * @inner ℝ _ _ (s.v - P s.v) en := by
    change ‖un‖ ^ 2 = _
    exact norm_two_term_sq _ _ _ (le_of_lt hμ')
  have h_un_eq' : Un = ‖s.v - P s.v‖ ^ 2 +
      2 * Real.sqrt μ' * @inner ℝ _ _ (s.v - P s.v) en + μ' * ‖en‖ ^ 2 := by
    linarith
  have h_Tn1_exp : Tn1 = (1 - a) / 2 * ‖P s.v‖ ^ 2 -
      (1 - a) * Real.sqrt η * @inner ℝ _ _ (P s.v) (P gn) +
      (1 - a) / 2 * η * ‖P gn‖ ^ 2 := by
    rw [hTn1_val, h_expand, h_inner, h_norm_smul]; ring
  have h_sqrt_prod : Real.sqrt μ' * Real.sqrt η = a := by
    rw [ha_def, ← Real.sqrt_mul (le_of_lt hμ')]
  have h2a : 2 * Real.sqrt μ' * Real.sqrt η = 2 * a := by
    have h : (2 : ℝ) * Real.sqrt μ' * Real.sqrt η =
        2 * (Real.sqrt μ' * Real.sqrt η) := by ring
    rw [h, h_sqrt_prod]
  -- ═══ G: Segment estimate ═══
  have h_diff_eq : x'n - s.x = Real.sqrt η • s.v := by
    change s.x + Real.sqrt η • s.v - s.x = _; abel
  have h_diff_sq : ‖x'n - s.x‖ ^ 2 = η * ‖s.v‖ ^ 2 := by
    rw [h_diff_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg η), mul_pow,
      Real.sq_sqrt (le_of_lt hη_pos)]
  have h_inner_diff : @inner ℝ _ _ gn (x'n - s.x) =
      Real.sqrt η * @inner ℝ _ _ gn s.v := by
    rw [h_diff_eq, inner_smul_right]
  -- ═══ H: Apply flat_case_arithmetic ═══
  have hFn1_descent : Fn1 ≤ Fnprime - η / 2 * (‖P gn‖ ^ 2 + ‖gn - P gn‖ ^ 2) := by
    have h_mid : Fn1 ≤ Fnprime - η / 2 * ‖gn‖ ^ 2 := h_f_upper
    have h_eq : η / 2 * ‖gn‖ ^ 2 = η / 2 * (‖P gn‖ ^ 2 + ‖gn - P gn‖ ^ 2) := by
      rw [hG_pyth]
    linarith
  have h_segment_arith :
      Real.sqrt η * (@inner ℝ _ _ (P gn) (P s.v) +
        @inner ℝ _ _ (gn - P gn) (s.v - P s.v)) ≥
      Fnprime - Fn - ε * η / 2 * (‖P s.v‖ ^ 2 + ‖s.v - P s.v‖ ^ 2) := by
    have h1 := h_seg
    rw [h_inner_diff, h_diff_sq] at h1
    rw [h_ip_decomp, hV_pyth] at h1
    rw [hFnprime_def, hFn_def]
    linarith
  have h_aiming_arith : @inner ℝ _ _ (gn - P gn) en ≥
      Fnprime + μ' / 2 * ‖en‖ ^ 2 - |@inner ℝ _ _ gn (P en)| := by
    have h_aim' : @inner ℝ _ _ gn en ≥ Fnprime + μ' / 2 * ‖en‖ ^ 2 := h_aim
    have hle := le_abs_self (@inner ℝ _ _ gn (P en))
    linarith [h_ipGE_decomp]
  have h_inner_comm_en_ppg : @inner ℝ _ _ en (gn - P gn) =
      @inner ℝ _ _ (gn - P gn) en := real_inner_comm _ _
  have hwn_sq_arith : ‖wn‖ ^ 2 =
      (1 - a) ^ 2 * ‖s.v - P s.v‖ ^ 2 + μ' * ‖en‖ ^ 2 +
      η * ‖gn - P gn‖ ^ 2 +
      2 * (1 - a) * Real.sqrt μ' * @inner ℝ _ _ (s.v - P s.v) en -
      2 * (1 - a) * Real.sqrt η * @inner ℝ _ _ (gn - P gn) (s.v - P s.v) -
      2 * a * @inner ℝ _ _ (gn - P gn) en := by
    rw [h_wn_sq, h2a, h_inner_comm_en_ppg]
    have h_ic3 : @inner ℝ _ _ (s.v - P s.v) (gn - P gn) =
        @inner ℝ _ _ (gn - P gn) (s.v - P s.v) := real_inner_comm _ _
    rw [h_ic3]
  have hTn1_arith : Tn1 = (1 - a) / 2 * ‖P s.v‖ ^ 2 -
      (1 - a) * Real.sqrt η * @inner ℝ _ _ (P gn) (P s.v) +
      (1 - a) * η / 2 * ‖P gn‖ ^ 2 := by
    have h_PgPv_comm : @inner ℝ _ _ (P s.v) (P gn) =
        @inner ℝ _ _ (P gn) (P s.v) := real_inner_comm _ _
    rw [h_Tn1_exp, h_PgPv_comm]; ring
  have hTn_arith : Tn = (1 + a) ^ 2 / (2 * (1 - a)) * ‖P s.v‖ ^ 2 := by
    rw [hTn_def, hlam_def]
  have hpe_abs_nn : (0 : ℝ) ≤ |@inner ℝ _ _ gn (P en)| := abs_nonneg _
  exact flat_case_arithmetic a ha_pos ha_lt1
    η μ' (Real.sqrt μ') (Real.sqrt η)
    hη_pos hμ' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (le_of_lt hμ')) (Real.sq_sqrt (le_of_lt hη_pos))
    h_sqrt_prod
    (ε * η) (mul_nonneg (le_of_lt hε_pos) (le_of_lt hη_pos)) hε_bound
    Fn Fn1 Fnprime hgap_nn hgap1_nn hgap'_nn
    (‖P s.v‖ ^ 2) (‖s.v - P s.v‖ ^ 2) (‖P gn‖ ^ 2) (‖gn - P gn‖ ^ 2) (‖en‖ ^ 2)
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (@inner ℝ _ _ (gn - P gn) en) (@inner ℝ _ _ (P gn) (P s.v))
    (@inner ℝ _ _ (gn - P gn) (s.v - P s.v)) (@inner ℝ _ _ (s.v - P s.v) en)
    (|@inner ℝ _ _ gn (P en)|) hpe_abs_nn
    hFn1_descent h_segment_arith h_aiming_arith
    (‖wn‖ ^ 2) hwn_sq_arith
    Un h_un_eq'
    Tn1 hTn1_arith
    Tn hTn_arith

end Basin

end
