import Basin.Assembly

/-!
# from the component bounds to the scalar error bound

the frame-perturbation bound (15) bounds the per-step error `E_n` by four
terms in `‖A‖`, `δ_n`, `‖Q_n v_{n+1}‖` and the product `Δ_n‖v_{n+1}‖`.
Lemmas 4 and 5 bound each of those in terms of `s_n = √(L_n/L)`.  This
file performs the substitution, producing exactly the scalar hypothesis `herr`
of the induction:

`E_n·τ² ≤ L·s³·τ·C_E^lin + L·s⁴·Q`,
`C_E^lin = √2C_δ + 2ℓ√λ K_hK_w`,  `Q = C_δ²/2 + ℓ²λK_h²K_w²`.

This is Step 3 of Appendix F of the paper, which bounds the four terms of (15).
-/

noncomputable section

namespace Basin

/-- **The substitution step.**  `SL = √L`, so `SL² = L`.  `el` is the (R3)
Lipschitz constant of the projection in force on the tube the iterates occupy;
it enters through `Δ_n ≤ ℓK_hK_w s²√L/τ`. -/
theorem err_scalar_of_components
    {Err normA delta Deltav normQv Lc s SL tau lam D el Kh Kw : ℝ}
    (hSL : SL ^ 2 = Lc) (hSLnn : 0 ≤ SL) (hs : 0 ≤ s) (htau : 0 < tau)
    (hlam : 0 < lam) (hD : 0 ≤ D) (hel : 0 ≤ el) (hKh : 0 ≤ Kh) (hKw : 0 ≤ Kw)
    (_hAnn : 0 ≤ normA) (hdnn : 0 ≤ delta) (hDvnn : 0 ≤ Deltav)
    (_hQvnn : 0 ≤ normQv)
    (hA : normA ≤ Real.sqrt 2 * s * SL)
    (hdelta : delta ≤ s ^ 2 * SL / tau * D)
    (hDv : Deltav ≤ el * Kh * Kw * s ^ 2 * SL / tau)
    (hQv : normQv ≤ s * SL / Real.sqrt lam)
    (hErr : Err ≤ normA * delta + delta ^ 2 / 2
              + 2 * lam * normQv * Deltav + lam * Deltav ^ 2) :
    Err * tau ^ 2
      ≤ Lc * s ^ 3 * tau * (Real.sqrt 2 * D + 2 * el * Real.sqrt lam * Kh * Kw)
        + Lc * s ^ 4 * (D ^ 2 / 2 + el ^ 2 * lam * Kh ^ 2 * Kw ^ 2) := by
  have htau2 : (0:ℝ) < tau ^ 2 := by positivity
  have hsl : Real.sqrt lam > 0 := Real.sqrt_pos.mpr hlam
  have hslsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  have hd2 : 0 ≤ s ^ 2 * SL / tau * D := by positivity
  have hDv2 : 0 ≤ el * Kh * Kw * s ^ 2 * SL / tau := by positivity
  -- Term 1 : ‖A‖·δ
  have T1 : normA * delta ≤ Real.sqrt 2 * D * Lc * s ^ 3 / tau := by
    have h1 : normA * delta ≤ (Real.sqrt 2 * s * SL) * (s ^ 2 * SL / tau * D) :=
      mul_le_mul hA hdelta hdnn (by positivity)
    have h2 : (Real.sqrt 2 * s * SL) * (s ^ 2 * SL / tau * D)
        = Real.sqrt 2 * D * (SL ^ 2) * s ^ 3 / tau := by field_simp
    rw [h2, hSL] at h1; exact h1
  -- Term 2 : δ²/2
  have T2 : delta ^ 2 ≤ D ^ 2 * Lc * s ^ 4 / tau ^ 2 := by
    have h1 : delta ^ 2 ≤ (s ^ 2 * SL / tau * D) ^ 2 :=
      pow_le_pow_left₀ hdnn hdelta 2
    have h2 : (s ^ 2 * SL / tau * D) ^ 2 = D ^ 2 * (SL ^ 2) * s ^ 4 / tau ^ 2 := by
      field_simp
    rw [h2, hSL] at h1; exact h1
  -- Term 3 : 2λ‖Qv‖Δ
  have T3 : 2 * lam * normQv * Deltav
      ≤ 2 * el * Real.sqrt lam * Kh * Kw * Lc * s ^ 3 / tau := by
    have h1 : normQv * Deltav
        ≤ (s * SL / Real.sqrt lam) * (el * Kh * Kw * s ^ 2 * SL / tau) :=
      mul_le_mul hQv hDv hDvnn (by positivity)
    have h2 : 2 * lam * (normQv * Deltav)
        ≤ 2 * lam * ((s * SL / Real.sqrt lam)
            * (el * Kh * Kw * s ^ 2 * SL / tau)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * lam * ((s * SL / Real.sqrt lam)
          * (el * Kh * Kw * s ^ 2 * SL / tau))
        = 2 * el * (lam / Real.sqrt lam) * Kh * Kw * (SL ^ 2) * s ^ 3 / tau := by
      field_simp
    have h4 : lam / Real.sqrt lam = Real.sqrt lam := by
      rw [eq_comm, eq_div_iff (ne_of_gt hsl)]; exact hslsq
    rw [h3, h4, hSL] at h2
    calc 2 * lam * normQv * Deltav = 2 * lam * (normQv * Deltav) := by ring
      _ ≤ 2 * el * Real.sqrt lam * Kh * Kw * Lc * s ^ 3 / tau := h2
  -- Term 4 : λΔ²
  have T4 : lam * Deltav ^ 2
      ≤ el ^ 2 * lam * Kh ^ 2 * Kw ^ 2 * Lc * s ^ 4 / tau ^ 2 := by
    have h1 : Deltav ^ 2 ≤ (el * Kh * Kw * s ^ 2 * SL / tau) ^ 2 :=
      pow_le_pow_left₀ hDvnn hDv 2
    have h2 : (el * Kh * Kw * s ^ 2 * SL / tau) ^ 2
        = el ^ 2 * Kh ^ 2 * Kw ^ 2 * (SL ^ 2) * s ^ 4 / tau ^ 2 := by
      field_simp
    rw [h2, hSL] at h1
    have := mul_le_mul_of_nonneg_left h1 hlam.le
    calc lam * Deltav ^ 2
        ≤ lam * (el ^ 2 * Kh ^ 2 * Kw ^ 2 * Lc * s ^ 4 / tau ^ 2) := this
      _ = el ^ 2 * lam * Kh ^ 2 * Kw ^ 2 * Lc * s ^ 4 / tau ^ 2 := by ring
  -- assemble and clear the denominators
  have hsum : Err ≤ Real.sqrt 2 * D * Lc * s ^ 3 / tau
      + D ^ 2 * Lc * s ^ 4 / tau ^ 2 / 2
      + 2 * el * Real.sqrt lam * Kh * Kw * Lc * s ^ 3 / tau
      + el ^ 2 * lam * Kh ^ 2 * Kw ^ 2 * Lc * s ^ 4 / tau ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hsum htau2.le
  have hrhs : (Real.sqrt 2 * D * Lc * s ^ 3 / tau
      + D ^ 2 * Lc * s ^ 4 / tau ^ 2 / 2
      + 2 * el * Real.sqrt lam * Kh * Kw * Lc * s ^ 3 / tau
      + el ^ 2 * lam * Kh ^ 2 * Kw ^ 2 * Lc * s ^ 4 / tau ^ 2) * tau ^ 2
      = Lc * s ^ 3 * tau * (Real.sqrt 2 * D + 2 * el * Real.sqrt lam * Kh * Kw)
        + Lc * s ^ 4 * (D ^ 2 / 2 + el ^ 2 * lam * Kh ^ 2 * Kw ^ 2) := by
    field_simp; ring
  rw [hrhs] at hmul
  exact hmul

end Basin

end
