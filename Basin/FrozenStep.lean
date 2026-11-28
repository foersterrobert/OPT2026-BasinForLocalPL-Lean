import Basin.MainTheorem
import Basin.FrozenStepFlat

/-!
# the frozen step, discharged

`hfrozen` was a hypothesis.  It is now a theorem.

The Gupta–Wojtowytsch one-step computation lives inside the frozen-frame
development as an anonymous `have` in the middle of the contraction proof.
`frozen_step_flat` (`Basin/FrozenStepFlat.lean`) hoists
it out unchanged: it mentions no base point, no neighbourhood, no `fderiv`, and
no `argminSet`, so it applies verbatim **per step with a moving projector**.

Its conclusion carries a slack term `a·|⟪gₙ, Pₙeₙ⟫|` — the projector-freezing
error.  Under this development this term is **identically zero**, because `Pₙeₙ = 0` by
`ReachFrame.tang_normal`.  That identity is the whole content of the moving
frame, and here is where it pays.
-/

noncomputable section

namespace Basin

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

/-- The frozen-frame auxiliary vector, in closed form.  Verified by `module`:
subtracting the curvature error from the auxiliary variable of the stepped state
*is* the frozen-frame auxiliary vector `P^⊥v_{n+1} + √μ̄ ẽ_{n+1}`. -/
theorem auxVar_sub_curvErr_seq (G : ReachFrame S τ ω) (f : E d → ℝ)
    (mu η ρ : ℝ) (s₀ : NesterovState d) (n : ℕ) :
    auxVarOfState (G.tang (G.proj (look f η ρ s₀ n))) mu G.proj η
        (nesterovStep f η ρ (nesterovSeqGen f η ρ s₀ n))
      - Real.sqrt mu • curvatureErrorOfState
          (↑(G.tang (G.proj (look f η ρ s₀ n)))) G.proj f η ρ
          (nesterovSeqGen f η ρ s₀ n)
    = ((nesterovStep f η ρ (nesterovSeqGen f η ρ s₀ n)).v
        - G.tang (G.proj (look f η ρ s₀ n))
            (nesterovStep f η ρ (nesterovSeqGen f η ρ s₀ n)).v)
      + Real.sqrt mu • G.frozenNres (look f η ρ s₀ n) (look f η ρ s₀ (n + 1)) := by
  simp only [look, nesterovSeqGen_succ, auxVarOfState, curvatureErrorOfState,
    normalDispOfState, ReachFrame.frozenNres, ReachFrame.nres]
  module

set_option maxHeartbeats 1000000 in
-- the frozen step expands both squares of the Lyapunov function
/-- **Proposition 2, in the moving frame.**  This is `hfrozen`, proved. -/
theorem frozen_step_basin (G : ReachFrame S τ ω) (f : E d → ℝ)
    {η ρ μbar ε a : ℝ} (s₀ : NesterovState d) (n : ℕ)
    (hμbar : 0 < μbar) (hη_pos : 0 < η) (ha : a = Real.sqrt (μbar * η))
    (ha_pos : 0 < a) (ha_lt1 : a < 1) (hρ : ρ = (1 - a) / (1 + a))
    (hε_pos : 0 < ε) (hε_bound : ε * η ≤ a)
    (htube : look f η ρ s₀ n ∈ halfTube S ω)
    (h_descent : f (nesterovSeqGen f η ρ s₀ (n + 1)).x
      ≤ f (look f η ρ s₀ n) - η / 2 * ‖gradient f (look f η ρ s₀ n)‖ ^ 2)
    (h_aim : @inner ℝ _ _ (gradient f (look f η ρ s₀ n)) (G.nres (look f η ρ s₀ n))
      ≥ f (look f η ρ s₀ n) - fStar f
        + μbar / 2 * ‖G.nres (look f η ρ s₀ n)‖ ^ 2)
    (h_seg : @inner ℝ _ _ (gradient f (look f η ρ s₀ n))
        (look f η ρ s₀ n - (nesterovSeqGen f η ρ s₀ n).x)
      ≥ f (look f η ρ s₀ n) - f (nesterovSeqGen f η ρ s₀ n).x
        - ε / 2 * ‖look f η ρ s₀ n - (nesterovSeqGen f η ρ s₀ n).x‖ ^ 2)
    (hgap_nn : 0 ≤ f (nesterovSeqGen f η ρ s₀ n).x - fStar f)
    (hgap'_nn : 0 ≤ f (look f η ρ s₀ n) - fStar f)
    (hgap1_nn : 0 ≤ f (nesterovSeqGen f η ρ s₀ (n + 1)).x - fStar f) :
    lyapB (G.tang (G.proj (look f η ρ s₀ n))) (Real.sqrt μbar) (lam a)
        (f (nesterovSeqGen f η ρ s₀ (n + 1)).x - fStar f)
        (nesterovSeqGen f η ρ s₀ (n + 1)).v
        (G.frozenNres (look f η ρ s₀ n) (look f η ρ s₀ (n + 1)))
      ≤ (1 - a) * basinLyap G f (Real.sqrt μbar) (lam a) η ρ s₀ n := by
  have hpS : G.proj (look f η ρ s₀ n) ∈ S := G.proj_mem _ htube
  -- the two projector properties, from the strengthened `ReachFrame`
  have hP_sa : ∀ x y : E d,
      @inner ℝ _ _ (G.tang (G.proj (look f η ρ s₀ n)) x) y
        = @inner ℝ _ _ x (G.tang (G.proj (look f η ρ s₀ n)) y) :=
    G.tang_selfadj _ hpS
  have hP_id : ∀ x : E d,
      G.tang (G.proj (look f η ρ s₀ n)) (G.tang (G.proj (look f η ρ s₀ n)) x)
        = G.tang (G.proj (look f η ρ s₀ n)) x := G.tang_idem _ hpS
  -- **the moving-frame identity**: the projector-freezing slack is exactly zero
  have hkill : G.tang (G.proj (look f η ρ s₀ n))
      ((nesterovSeqGen f η ρ s₀ n).lookahead η
        - G.proj ((nesterovSeqGen f η ρ s₀ n).lookahead η)) = 0 :=
    G.tang_normal _ htube
  -- the RHS, expanded into the state-level vocabulary
  have hRHS : basinLyap G f (Real.sqrt μbar) (lam a) η ρ s₀ n
      = lyapunovOfState (G.tang (G.proj (look f η ρ s₀ n))) μbar G.proj f η
          (nesterovSeqGen f η ρ s₀ n) := by rw [ha]; rfl
  have key := frozen_step_flat f G.proj (G.tang (G.proj (look f η ρ s₀ n)))
    μbar η ρ ε a hμbar hη_pos ha ha_pos ha_lt1 hρ hε_pos hε_bound hP_sa hP_id
    (nesterovSeqGen f η ρ s₀ n) h_descent h_aim h_seg hgap_nn hgap'_nn hgap1_nn
  rw [auxVar_sub_curvErr_seq G f μbar η ρ s₀ n, hkill] at key
  rw [hRHS]
  simpa [lyapB, lam, nesterovSeqGen_succ] using key

end Basin

end
