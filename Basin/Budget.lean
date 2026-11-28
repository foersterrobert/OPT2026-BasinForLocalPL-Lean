import Basin.Constants

/-!
# the budget arithmetic

The single lemma of this file is the step of the assembly that converts the
per-step error bound

`E · τ² ≤ L·s³·τ·C_E^lin + L·s⁴·Q`      (linear part + quadratic part)

into the contraction budget `E ≤ θ·a·L·s²`, using the budget
`s·C_E ≤ θ·a·τ` of (8) together with the radius entry `14500·s ≤ τ`.

This is the paper's own absorption: `s/τ ≤ 1/14500` turns the `O(s⁴)` part into
`(Q/14500)·L s³ τ`, and `C_E := C_E^lin + Q/14500` is *defined* so that the two
parts sum to `C_E`.  There is no circularity — `14500` is the fixed number of
the reach entry of the basin radius, and `C_E` is computed from it.  At `κ = 1`
the quadratic part is `4.0 %` of `C_E`, against the `50 %` that a
`C_E = (3/2)C_E^lin` absorption would cost.
-/

noncomputable section

namespace Basin

/-- **Quadratic absorption + budget.**  This is the absorption step of
Appendix F of the paper ("The constants"). -/
theorem budget_absorb {E Lc s tau CEv CEl Q th a : ℝ}
    (hs : 0 ≤ s) (htau : 0 < tau) (hLc : 0 ≤ Lc)
    (hCE : CEv = CEl + Q / 14500)
    (hQ : 0 ≤ Q) (hrad : 14500 * s ≤ tau)
    (hbudget : s * CEv ≤ th * a * tau)
    (hE : E * tau ^ 2 ≤ Lc * s ^ 3 * tau * CEl + Lc * s ^ 4 * Q) :
    E ≤ th * a * Lc * s ^ 2 := by
  have htau2 : (0:ℝ) < tau ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ htau2
  refine le_trans hE ?_
  -- (1) the quadratic part:  `L s⁴ Q = (L s³ Q)·s ≤ (L s³ Q)·(τ/14500)`
  have hquad : Lc * s ^ 4 * Q ≤ Lc * s ^ 3 * tau * (Q / 14500) := by
    have hcoef : (0:ℝ) ≤ Lc * s ^ 3 * Q := by positivity
    have h1 : Lc * s ^ 3 * Q * (14500 * s) ≤ Lc * s ^ 3 * Q * tau :=
      mul_le_mul_of_nonneg_left hrad hcoef
    nlinarith [h1]
  -- (2) sum the two parts into `C_E`
  have hsum : Lc * s ^ 3 * tau * CEl + Lc * s ^ 4 * Q
      ≤ Lc * s ^ 3 * tau * CEv := by
    rw [hCE]; nlinarith [hquad]
  -- (3) the budget of (8)
  have hfin : Lc * s ^ 3 * tau * CEv ≤ th * a * Lc * s ^ 2 * tau ^ 2 := by
    have hcoef : (0:ℝ) ≤ Lc * s ^ 2 * tau := by positivity
    have h1 : Lc * s ^ 2 * tau * (s * CEv) ≤ Lc * s ^ 2 * tau * (th * a * tau) :=
      mul_le_mul_of_nonneg_left hbudget hcoef
    nlinarith [h1]
  linarith

end Basin

end
