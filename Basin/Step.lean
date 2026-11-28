import Basin.ErrorBound
import Basin.Geometry

/-!
# the one-step estimate

Combines, for a single step `x'_n ↦ x'_{n+1}`:

* **Proposition 2** (frozen step) — taken as the hypothesis `hfrozen`; this is the
  Gupta–Wojtowytsch computation, unchanged by this development, because in the moving
  frame the identity `P_n e_n = 0` kills its aiming-defect term;
* **Lemma 4** (curvature error) — `norm_curvErr_le_lip`, proved;
* **Lemma 5** (coercivity) — taken as the hypotheses `hv`, `hh`, `hae`;
* **the frame-perturbation bound (15)** — `lyapB_frame_change`, proved;

and produces exactly the scalar hypothesis `herr` of the induction.

The two bounds `‖A‖ ≤ √2·s·√L` and `‖Q_n v_{n+1}‖ ≤ s√L/√λ` are *not* assumed:
they follow from the frozen-step inequality itself, since every term of the
Lyapunov function is nonnegative.

## The two sharp inputs

`el` is the (R3) Lipschitz constant of the projection valid *between the two
points of the step* (`hlip`), not the constant `2` of the tube `S^{τ/2}`; and
`sth = √(1-θ)` is the exact ratio `a/a'`, which is where the paper's `1/√2` in
front of the `ξ` group of `C_δ` comes from.  With `el = ℓ` and `sth = 1/√2`
the coefficient produced below is *verbatim* the paper's

`C_δ = ℓK_hK_w + (ℓK_hKₑ' + (ℓ²/2)K_h²a')/√2`.
-/

noncomputable section

namespace Basin

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

/-- The normal residual predicted by the *frozen* frame at `x`:
`ẽ = e_x + P_x^⊥(y-x)`.  Proposition 2 controls the Lyapunov value at this
configuration; the frame-perturbation bound (15) then moves to the true frame at `y`. -/
def ReachFrame.frozenNres (G : ReachFrame S τ ω) (x y : E d) : E d :=
  G.nres x + ((y - x) - G.tang (G.proj x) (y - x))

/-- By construction `e_y - ẽ = ξ`, the curvature error. -/
theorem ReachFrame.nres_sub_frozenNres (G : ReachFrame S τ ω) (x y : E d) :
    G.nres y - G.frozenNres x y = G.curvErr x y := by
  simp only [ReachFrame.frozenNres, ReachFrame.curvErr]; abel

/-- `x ≤ y` from `x² ≤ y²` for nonnegatives. -/
theorem le_of_sq_le_sq' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) :
    x ≤ y := by
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this

set_option maxHeartbeats 1000000 in
-- the substitution instantiates six opaque constants at once; raise the budget
/-- **The one-step estimate.**  `x = x'_n`, `y = x'_{n+1}`, `v' = v_{n+1}`,
`fv' = f(x_{n+1}) - f⋆`, `Ln = L_n = L·s²`, `smu = √μ̄ = a√L`. -/
theorem step_err_bound (G : ReachFrame S τ ω)
    {Lc s SL a ap lam smu el sth Ke2n Khn Kwn Ln fv' : ℝ} {x y v' : E d}
    (hvar : ∀ p ∈ S, ∀ q ∈ S, ‖p - q‖ < ω → ‖G.tang p - G.tang q‖ ≤ ‖p - q‖ / τ)
    (hx : x ∈ halfTube S ω) (hy : y ∈ halfTube S ω)
    (hLc : 0 < Lc) (hs : 0 ≤ s) (hSL : SL ^ 2 = Lc) (hSLnn : 0 ≤ SL)
    (hLn : Ln = Lc * s ^ 2) (hfv' : 0 ≤ fv')
    (hlam : 0 < lam) (ha0 : 0 ≤ a) (hap0 : 0 ≤ ap)
    (hel : 0 ≤ el) (hsth0 : 0 ≤ sth) (hasth : a ≤ sth * ap)
    (hKe : 0 ≤ Ke2n) (hKh : 0 ≤ Khn) (hKw : 0 ≤ Kwn)
    (hsmu : smu = a * SL)
    -- **(R3)** at the radius the two points actually occupy
    (hlip : ‖G.proj y - G.proj x‖ ≤ el * ‖y - x‖)
    -- the two projections are close enough for the *local* (R2) to apply
    (hclose : ‖G.proj y - G.proj x‖ < ω)
    (hfrozen : lyapB (G.tang (G.proj x)) smu lam fv' v' (G.frozenNres x y)
      ≤ (1 - a) * Ln)
    (hv : ‖v'‖ ≤ Kwn * s * SL)
    (hh : ‖y - x‖ ≤ Khn * s)
    (hae : ap * ‖G.nres y‖ ≤ Ke2n * s) :
    (lyapB (G.tang (G.proj y)) smu lam fv' v' (G.nres y) - (1 - a) * Ln) * τ ^ 2
      ≤ Lc * s ^ 3 * τ
          * (Real.sqrt 2
                * (el * Khn * Kwn
                    + sth * (el * Khn * Ke2n + el ^ 2 / 2 * Khn ^ 2 * ap))
              + 2 * el * Real.sqrt lam * Khn * Kwn)
        + Lc * s ^ 4
          * ((el * Khn * Kwn
                + sth * (el * Khn * Ke2n + el ^ 2 / 2 * Khn ^ 2 * ap)) ^ 2 / 2
              + el ^ 2 * lam * Khn ^ 2 * Kwn ^ 2) := by
  have hτ : 0 < τ := G.tau_pos
  have hω : 0 < ω := G.om_pos
  have hωτ : ω ≤ τ := G.om_le
  set Q : E d →L[ℝ] E d := G.tang (G.proj x) with hQ
  set Q' : E d →L[ℝ] E d := G.tang (G.proj y) with hQ'
  set etil : E d := G.frozenNres x y with hetil
  set e' : E d := G.nres y with he'
  set A : E d := (v' - Q v') + smu • etil with hA
  set D : ℝ := el * Khn * Kwn
      + sth * (el * Khn * Ke2n + el ^ 2 / 2 * Khn ^ 2 * ap) with hD
  have hDnn : 0 ≤ D := by
    rw [hD]
    have h1 : (0:ℝ) ≤ el * Khn * Kwn := by positivity
    have h2 : (0:ℝ) ≤ el * Khn * Ke2n + el ^ 2 / 2 * Khn ^ 2 * ap := by positivity
    have h3 : (0:ℝ) ≤ sth * (el * Khn * Ke2n + el ^ 2 / 2 * Khn ^ 2 * ap) :=
      mul_nonneg hsth0 h2
    linarith
  have hsmunn : 0 ≤ smu := by rw [hsmu]; exact mul_nonneg ha0 hSLnn
  have hKhs : 0 ≤ Khn * s := mul_nonneg hKh hs
  -- the frozen value is bounded by `L_n = L·s²`
  have hfz : fv' + ‖A‖ ^ 2 / 2 + lam * ‖Q v'‖ ^ 2 ≤ Lc * s ^ 2 := by
    have h2 := hfrozen
    simp only [lyapB, ← hA] at h2
    have h1 : (1 - a) * Ln ≤ Lc * s ^ 2 := by
      rw [hLn]
      nlinarith [mul_nonneg ha0 (mul_nonneg hLc.le (sq_nonneg s))]
    linarith
  -- (1) ‖A‖ ≤ √2·s·√L, from the frozen inequality alone
  have hAb : ‖A‖ ≤ Real.sqrt 2 * s * SL := by
    refine le_of_sq_le_sq' (norm_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hs) hSLnn) ?_
    have hsq2 : (Real.sqrt 2 * s * SL) ^ 2 = 2 * SL ^ 2 * s ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
    rw [hsq2, hSL]
    linarith [hfz, hfv', mul_nonneg hlam.le (sq_nonneg ‖Q v'‖)]
  -- (2) ‖Q v'‖ ≤ s·√L/√λ, likewise
  have hQvb : ‖Q v'‖ ≤ s * SL / Real.sqrt lam := by
    refine le_of_sq_le_sq' (norm_nonneg _)
      (div_nonneg (mul_nonneg hs hSLnn) (Real.sqrt_nonneg _)) ?_
    have hsq : (s * SL / Real.sqrt lam) ^ 2 = SL ^ 2 * s ^ 2 / lam := by
      rw [div_pow, mul_pow, Real.sq_sqrt hlam.le]; ring
    rw [hsq, hSL, le_div_iff₀ hlam]
    linarith [hfz, hfv', sq_nonneg ‖A‖]
  -- (3) Δ = ‖(Q'-Q)v'‖ ≤ ℓ K_h K_w s² √L / τ   [(R2) + (R3) + coercivity]
  have hDelta : ‖Q' v' - Q v'‖ ≤ el * Khn * Kwn * s ^ 2 * SL / τ := by
    have hvarpq : ‖Q' - Q‖ ≤ ‖G.proj y - G.proj x‖ / τ :=
      hvar _ (G.proj_mem y hy) _ (G.proj_mem x hx) hclose
    have hnum : ‖G.proj y - G.proj x‖ ≤ el * (Khn * s) := by
      refine le_trans hlip ?_
      exact mul_le_mul_of_nonneg_left hh hel
    have hdiv : ‖G.proj y - G.proj x‖ / τ ≤ el * (Khn * s) / τ := by gcongr
    have hop : ‖Q' - Q‖ ≤ el * (Khn * s) / τ := le_trans hvarpq hdiv
    have hstep : ‖Q' v' - Q v'‖ ≤ ‖Q' - Q‖ * ‖v'‖ := by
      rw [← sub_apply]
      exact ContinuousLinearMap.le_opNorm _ _
    calc ‖Q' v' - Q v'‖ ≤ ‖Q' - Q‖ * ‖v'‖ := hstep
      _ ≤ (el * (Khn * s) / τ) * (Kwn * s * SL) :=
          mul_le_mul hop hv (norm_nonneg _)
            (div_nonneg (by positivity) hτ.le)
      _ = el * Khn * Kwn * s ^ 2 * SL / τ := by field_simp
  -- (4) √μ̄·‖ξ‖ ≤ s²√L/τ · sth·(ℓK_hKₑ' + (ℓ²/2)K_h²a')   [Lemma 4 + coercivity]
  have hxi : ‖e' - etil‖
      ≤ el / τ * ‖y - x‖ * ‖e'‖ + el ^ 2 / (2 * τ) * ‖y - x‖ ^ 2 := by
    rw [he', hetil, G.nres_sub_frozenNres x y]
    exact G.norm_curvErr_le_lip hvar x y hx hy hlip hclose
  have hae' : a * ‖e'‖ ≤ sth * (Ke2n * s) := by
    have h1 : a * ‖e'‖ ≤ (sth * ap) * ‖e'‖ :=
      mul_le_mul_of_nonneg_right hasth (norm_nonneg _)
    have h2 : (sth * ap) * ‖e'‖ = sth * (ap * ‖e'‖) := by ring
    have h3 : sth * (ap * ‖e'‖) ≤ sth * (Ke2n * s) :=
      mul_le_mul_of_nonneg_left hae hsth0
    linarith
  have hsmuxi : smu * ‖e' - etil‖
      ≤ sth * (el * Khn * Ke2n + el ^ 2 / 2 * Khn ^ 2 * ap) * s ^ 2 * SL / τ := by
    have h1 : smu * ‖e' - etil‖
        ≤ smu * (el / τ * ‖y - x‖ * ‖e'‖ + el ^ 2 / (2 * τ) * ‖y - x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hxi hsmunn
    have hrw : smu * (el / τ * ‖y - x‖ * ‖e'‖ + el ^ 2 / (2 * τ) * ‖y - x‖ ^ 2)
        = SL * (el / τ) * (‖y - x‖ * (a * ‖e'‖))
          + SL * (el ^ 2 / (2 * τ)) * (a * ‖y - x‖ ^ 2) := by rw [hsmu]; ring
    have hb1 : ‖y - x‖ * (a * ‖e'‖) ≤ (Khn * s) * (sth * (Ke2n * s)) :=
      mul_le_mul hh hae' (mul_nonneg ha0 (norm_nonneg _)) hKhs
    have hb2 : a * ‖y - x‖ ^ 2 ≤ (sth * ap) * (Khn * s) ^ 2 := by
      have hsq : ‖y - x‖ ^ 2 ≤ (Khn * s) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hh 2
      calc a * ‖y - x‖ ^ 2 ≤ a * (Khn * s) ^ 2 := mul_le_mul_of_nonneg_left hsq ha0
        _ ≤ (sth * ap) * (Khn * s) ^ 2 := mul_le_mul_of_nonneg_right hasth (sq_nonneg _)
    have hc1 : (0:ℝ) ≤ SL * (el / τ) := by positivity
    have hc2 : (0:ℝ) ≤ SL * (el ^ 2 / (2 * τ)) := by positivity
    have h2 : SL * (el / τ) * (‖y - x‖ * (a * ‖e'‖))
          + SL * (el ^ 2 / (2 * τ)) * (a * ‖y - x‖ ^ 2)
        ≤ SL * (el / τ) * ((Khn * s) * (sth * (Ke2n * s)))
          + SL * (el ^ 2 / (2 * τ)) * ((sth * ap) * (Khn * s) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hb1 hc1)
                 (mul_le_mul_of_nonneg_left hb2 hc2)
    have h3 : SL * (el / τ) * ((Khn * s) * (sth * (Ke2n * s)))
          + SL * (el ^ 2 / (2 * τ)) * ((sth * ap) * (Khn * s) ^ 2)
        = sth * (el * Khn * Ke2n + el ^ 2 / 2 * Khn ^ 2 * ap) * s ^ 2 * SL / τ := by
      field_simp
    rw [hrw] at h1
    linarith [h1, h2, h3.le, h3.ge]
  -- (5) δ ≤ D·s²·√L/τ
  have hdelta : ‖((v' - Q' v') + smu • e') - A‖ ≤ s ^ 2 * SL / τ * D := by
    have h1 : ‖((v' - Q' v') + smu • e') - A‖
        ≤ ‖Q' v' - Q v'‖ + smu * ‖e' - etil‖ := by
      rw [hA]; exact norm_aux_change_le Q Q' hsmunn v' e' etil
    have h2 : el * Khn * Kwn * s ^ 2 * SL / τ
        + sth * (el * Khn * Ke2n + el ^ 2 / 2 * Khn ^ 2 * ap) * s ^ 2 * SL / τ
        = s ^ 2 * SL / τ * D := by rw [hD]; field_simp
    linarith [h1, hDelta, hsmuxi, h2.le, h2.ge]
  -- (6) the frame-perturbation bound (15), then the substitution
  have hL10 := lyapB_frame_change Q Q' smu lam fv' hlam.le v' e' etil
  simp only [← hA] at hL10
  have hErr : lyapB Q' smu lam fv' v' e' - (1 - a) * Ln
      ≤ ‖A‖ * ‖((v' - Q' v') + smu • e') - A‖
        + ‖((v' - Q' v') + smu • e') - A‖ ^ 2 / 2
        + 2 * lam * ‖Q v'‖ * ‖Q' v' - Q v'‖ + lam * ‖Q' v' - Q v'‖ ^ 2 := by
    linarith [hL10, hfrozen]
  exact err_scalar_of_components (Err := lyapB Q' smu lam fv' v' e' - (1 - a) * Ln)
    (normA := ‖A‖) (delta := ‖((v' - Q' v') + smu • e') - A‖)
    (Deltav := ‖Q' v' - Q v'‖) (normQv := ‖Q v'‖)
    hSL hSLnn hs hτ hlam hDnn hel hKh hKw
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    hAb hdelta hDelta hQvb hErr

end Basin

end
