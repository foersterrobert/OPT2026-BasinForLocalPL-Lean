import Basin.Step
import Basin.Assembly
import Basin.Scheme

/-!
# the moving frame along the trajectory

The objects Theorem 1 is stated in, on the actual Nesterov trajectory:

* `look` — the look-ahead point `x'_n = x_n + √η v_n`;
* `basinLyap` — the Lyapunov value `L_n = Λ_{P_n}(x_n, v_n, e_n)`, whose frame
  is re-centred at `p_n = π(x'_n)` at every step;
* `sPar` — the scale `s_n = √(L_n/L)` in which every coercivity bound of
  Lemma 5 is measured.

Together with the three elementary facts about `Λ_Q` proved here
(nonnegativity, `f(x_n) - f⋆ ≤ L_n`, and the initialization identity
`L₀ = (f(x₀)-f⋆) + (μ̄/2)dist(x₀,S)²` of (5)), this is all the interface the
one-step estimate of `Basin/Step.lean` and the induction of `Basin/Main.lean`
need.
-/

noncomputable section

namespace Basin

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

/-- The look-ahead point `x'_n = x_n + √η v_n` of the `n`-th iterate. -/
def look (f : E d → ℝ) (η ρ : ℝ) (s₀ : NesterovState d) (n : ℕ) : E d :=
  (nesterovSeqGen f η ρ s₀ n).lookahead η

/-- The Lyapunov value at step `n`: the frame is re-centred at
`π(x'_n)` at every step. -/
def basinLyap (G : ReachFrame S τ ω) (f : E d → ℝ) (smu lamv η ρ : ℝ)
    (s₀ : NesterovState d) (n : ℕ) : ℝ :=
  lyapB (G.tang (G.proj (look f η ρ s₀ n))) smu lamv
    (f (nesterovSeqGen f η ρ s₀ n).x - fStar f)
    (nesterovSeqGen f η ρ s₀ n).v (G.nres (look f η ρ s₀ n))

/-- `s_n = √(L_n/L)`, the scale that every coercivity bound is measured in. -/
def sPar (G : ReachFrame S τ ω) (f : E d → ℝ) (smu lamv η ρ : ℝ)
    (s₀ : NesterovState d) (Lc : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (basinLyap G f smu lamv η ρ s₀ n / Lc)

/-- Every term of `Λ_Q` is nonnegative. -/
theorem lyapB_nonneg {Q : E d →L[ℝ] E d} {smu lamv fv : ℝ} {v e : E d}
    (hlam : 0 ≤ lamv) (hfv : 0 ≤ fv) : 0 ≤ lyapB Q smu lamv fv v e := by
  simp only [lyapB]
  have h1 := sq_nonneg ‖(v - Q v) + smu • e‖
  have h2 := mul_nonneg hlam (sq_nonneg ‖Q v‖)
  linarith

/-- **The initialization bound (5), the identity.**  With `v₀ = 0` one has
`x'₀ = x₀`,
`Q₀v₀ = 0` and `‖e₀‖ = dist(x₀,S)`, so `L₀ = (f(x₀)-f⋆) + (μ̄/2)‖e₀‖²`. -/
theorem basinLyap_zero (G : ReachFrame S τ ω) (f : E d → ℝ) (smu lamv η ρ : ℝ)
    (x₀ : E d) :
    basinLyap G f smu lamv η ρ ⟨x₀, 0⟩ 0
      = (f x₀ - fStar f) + smu ^ 2 * ‖G.nres x₀‖ ^ 2 / 2 := by
  have hlk : look f η ρ (⟨x₀, 0⟩ : NesterovState d) 0 = x₀ := by
    simp [look, nesterovSeqGen, NesterovState.lookahead]
  simp only [basinLyap, lyapB, hlk, nesterovSeqGen, map_zero, sub_zero,
    zero_add, norm_zero, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- The suboptimality is dominated by the Lyapunov value. -/
theorem le_lyapB {Q : E d →L[ℝ] E d} {smu lamv fv : ℝ} {v e : E d}
    (hlam : 0 ≤ lamv) : fv ≤ lyapB Q smu lamv fv v e := by
  simp only [lyapB]
  have h1 := sq_nonneg ‖(v - Q v) + smu • e‖
  have h2 := mul_nonneg hlam (sq_nonneg ‖Q v‖)
  linarith

end Basin

end
