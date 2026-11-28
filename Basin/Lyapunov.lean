import Basin.Geometry
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# the Lyapunov value, the frame-change perturbation, and the recursion

`lyapB Q smu lam fv v e = fv + ‖(1-Q)v + smu·e‖²/2 + lam‖Qv‖²` is the paper's
`Λ_Q(x,v,e)` with `fv = f(x) - f⋆` and `smu = √μ̄`.

The two results are the paper's frame-perturbation bound (15)
(`lyapB_frame_change`, an elementary
perturbation bound for a change of projector) and the scalar recursion that
turns a per-step contraction into the geometric rate.
-/

noncomputable section

open scoped Topology NNReal

namespace Basin

variable {d : ℕ}

/-- `Λ_Q(x,v,e) = (f(x)-f⋆) + ½‖Q^⊥v + √μ̄ e‖² + λ‖Qv‖²`. -/
def lyapB (Q : E d →L[ℝ] E d) (smu lam fv : ℝ) (v e : E d) : ℝ :=
  fv + ‖(v - Q v) + smu • e‖ ^ 2 / 2 + lam * ‖Q v‖ ^ 2

/-- Elementary: `‖B‖² ≤ ‖A‖² + 2‖A‖‖B-A‖ + ‖B-A‖²`. -/
lemma sq_norm_le_add (A B : E d) :
    ‖B‖ ^ 2 ≤ ‖A‖ ^ 2 + 2 * ‖A‖ * ‖B - A‖ + ‖B - A‖ ^ 2 := by
  have h : ‖B‖ ≤ ‖A‖ + ‖B - A‖ := by
    calc ‖B‖ = ‖A + (B - A)‖ := by congr 1; abel
      _ ≤ ‖A‖ + ‖B - A‖ := norm_add_le _ _
  nlinarith [norm_nonneg A, norm_nonneg (B - A), norm_nonneg B]

/-- **The frame-perturbation bound (15).**  Changing the projector from
`Q` to `Q'`
and the normal error from `etil` to `e'` costs at most
`‖A‖δ + δ²/2 + 2λ‖Qv‖Δ + λΔ²`, where `A` is the old auxiliary vector,
`δ` the change in it, and `Δ = ‖(Q'-Q)v‖`. -/
theorem lyapB_frame_change (Q Q' : E d →L[ℝ] E d) (smu lam fv : ℝ)
    (hlam : 0 ≤ lam) (v e' etil : E d) :
    lyapB Q' smu lam fv v e' - lyapB Q smu lam fv v etil
      ≤ ‖(v - Q v) + smu • etil‖
          * ‖((v - Q' v) + smu • e') - ((v - Q v) + smu • etil)‖
        + ‖((v - Q' v) + smu • e') - ((v - Q v) + smu • etil)‖ ^ 2 / 2
        + 2 * lam * ‖Q v‖ * ‖Q' v - Q v‖ + lam * ‖Q' v - Q v‖ ^ 2 := by
  set A : E d := (v - Q v) + smu • etil with hA
  set B : E d := (v - Q' v) + smu • e' with hB
  have h1 : ‖B‖ ^ 2 ≤ ‖A‖ ^ 2 + 2 * ‖A‖ * ‖B - A‖ + ‖B - A‖ ^ 2 :=
    sq_norm_le_add A B
  have h2 : ‖Q' v‖ ^ 2 ≤ ‖Q v‖ ^ 2 + 2 * ‖Q v‖ * ‖Q' v - Q v‖
      + ‖Q' v - Q v‖ ^ 2 := sq_norm_le_add (Q v) (Q' v)
  have h2' : lam * ‖Q' v‖ ^ 2
      ≤ lam * (‖Q v‖ ^ 2 + 2 * ‖Q v‖ * ‖Q' v - Q v‖ + ‖Q' v - Q v‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h2 hlam
  simp only [lyapB, ← hA, ← hB]
  nlinarith [h1, h2']

/-- The change in the auxiliary vector is at most
`‖(Q'-Q)v‖ + √μ̄·‖ξ‖`, where `ξ = e' - etil`. -/
lemma norm_aux_change_le (Q Q' : E d →L[ℝ] E d) {smu : ℝ} (hsmu : 0 ≤ smu)
    (v e' etil : E d) :
    ‖((v - Q' v) + smu • e') - ((v - Q v) + smu • etil)‖
      ≤ ‖Q' v - Q v‖ + smu * ‖e' - etil‖ := by
  have hrw : ((v - Q' v) + smu • e') - ((v - Q v) + smu • etil)
      = -(Q' v - Q v) + smu • (e' - etil) := by
    rw [smul_sub]; abel
  rw [hrw]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsmu]

/-! ## The scalar recursion -/

/-- `(1 - t) ^ n ≤ exp (-(t * n))` for `0 ≤ t ≤ 1`. -/
lemma one_sub_pow_le_exp {t : ℝ} (ht1 : t ≤ 1) (n : ℕ) :
    (1 - t) ^ n ≤ Real.exp (-(t * n)) := by
  have hbase : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t)
    linarith
  have hnn : (0:ℝ) ≤ 1 - t := by linarith
  calc (1 - t) ^ n ≤ (Real.exp (-t)) ^ n := pow_le_pow_left₀ hnn hbase n
    _ = Real.exp (-t * n) := by rw [← Real.exp_nat_mul]; ring_nf
    _ = Real.exp (-(t * n)) := by ring_nf

end Basin

end
