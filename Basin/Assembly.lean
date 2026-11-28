import Basin.Budget
import Basin.Lyapunov

/-!
# the scalar arithmetic of the induction

The arithmetic that the paper's induction (Appendix E) runs on,
isolated from the trajectory.  Given

* a per-step estimate `L_{n+1} ≤ (1-a)L_n + E_n` (Proposition 2 plus
  the frame-perturbation bound (15)),
* the error bound `E_n τ² ≤ L·s_n³·τ·C_E^lin + L·s_n⁴·Q` with `s_n = √(L_n/L)`
  (Lemmas 4 and 5),
* budget `r·C_E ≤ θaτ`, the radius entry `14500·r ≤ τ` and `L_0 ≤ L·r²`,

the Lyapunov sequence decays geometrically at rate `1-(1-θ)a`.  The induction
itself is `Basin.basin_decay_with_invariant_budget` in `Basin/Main.lean`; this
file supplies the scalar steps it consumes.

**The induction closes on `L_n` and `dist(x_n,S)` alone.**  There is no
total-displacement bootstrap and the tangential drift never appears: that is the
structural gain of the moving frame, and it is what turns `κ^{-1}` and `κ^{-2}`
into `κ^{-1/2}`.
-/

noncomputable section

namespace Basin

/-- `√(L_n/L) ≤ r` whenever `L_n ≤ L r²`. -/
lemma sqrt_div_le {Ln Lc r : ℝ} (hLc : 0 < Lc) (hr : 0 ≤ r)
    (h : Ln ≤ Lc * r ^ 2) : Real.sqrt (Ln / Lc) ≤ r := by
  have h1 : Ln / Lc ≤ r ^ 2 := by
    rw [div_le_iff₀ hLc]; linarith [h]
  calc Real.sqrt (Ln / Lc) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt h1
    _ = r := Real.sqrt_sq hr

/-- `L·(√(L_n/L))² = L_n`. -/
lemma Lc_mul_sq_sqrt {Ln Lc : ℝ} (hLc : 0 < Lc) (hLn : 0 ≤ Ln) :
    Lc * (Real.sqrt (Ln / Lc)) ^ 2 = Ln := by
  rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ Ln / Lc)]
  field_simp

/-- The rate, in exponential form: `(1-(1-θ)a)^n ≤ exp(-(1-θ)a n)`. -/
theorem basin_rate {th a : ℝ} (hth : 0 ≤ th) (_hth2 : th ≤ 1 / 2)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    (1 - (1 - th) * a) ^ n ≤ Real.exp (-((1 - th) * a * n)) := by
  refine one_sub_pow_le_exp ?_ n
  nlinarith

end Basin

end
