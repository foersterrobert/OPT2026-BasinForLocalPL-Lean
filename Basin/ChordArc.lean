import Basin.Sagitta
import Basin.IntrinsicDist

/-!
# The midpoint refinement step — towards Boissonnat–Lieutier–Wintraecken, Thm 1

Boissonnat–Lieutier–Wintraecken's metric characterization of the reach,

  `d_S(a,b) ≤ 2τ·arcsin(|a-b|/(2τ))`   for `a, b ∈ S`, `|a-b| < 2τ`,

is proved by repeatedly bisecting: replace the chord `[a,b]` by the two chords
`[a,p]`, `[p,b]`, where `p` is the nearest point of `S` to the midpoint of
`[a,b]`.  This file proves the quantitative fact about that refinement that the
composition consumes, immediate from the sagitta bound of `Basin/Sagitta.lean`.

* `Basin.Federer.dist_midpoint_proj_le` — **the refinement contracts.**  With
  `2δ = |a-b|` and `ρ = τ - √(τ²-δ²)` the sagitta, `|a-p| ≤ δ + ρ`, so each
  bisection at least halves the segment, up to the quadratically small `ρ`.
  This is what makes the dyadic points converge.

The sum form `|a-p| + |b-p| ≤ 2√(δ² + ρ²)` — the quadratically sharp one, an
equality on a circle of radius `τ` — is not needed:
`Basin.Federer.arcOf_add_le` uses the two half-chord expansions
`‖a-p‖² = δ²+ζ+w²` and `‖b-p‖² = δ²-ζ+w²` separately rather than their sum, and
derives them inline.
-/

noncomputable section

open scoped Topology NNReal RealInnerProductSpace

namespace Basin

namespace Federer

variable {d : ℕ} {S : Set (E d)} {τ : ℝ}

/-- **The refinement contracts.**  `‖a - p‖ ≤ δ + ρ`: each bisection roughly
halves the chord, the deficit being the quadratically small sagitta.  This is
what drives the dyadic points to converge. -/
theorem dist_midpoint_proj_le {a b p : E d}
    (hp : ‖p - (a + (2 : ℝ)⁻¹ • (b - a))‖
      ≤ τ - Real.sqrt (τ ^ 2 - (‖b - a‖ / 2) ^ 2)) :
    ‖a - p‖ ≤ ‖b - a‖ / 2 + (τ - Real.sqrt (τ ^ 2 - (‖b - a‖ / 2) ^ 2)) := by
  set m : E d := a + (2 : ℝ)⁻¹ • (b - a) with hmdef
  have hsplit : a - p = (a - m) + (m - p) := by abel
  have ham : ‖a - m‖ = ‖b - a‖ / 2 := by
    have h : a - m = -((2 : ℝ)⁻¹ • (b - a)) := by rw [hmdef]; module
    rw [h, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < (2 : ℝ)⁻¹)]
    ring
  have hmp : ‖m - p‖ = ‖p - m‖ := norm_sub_rev _ _
  calc ‖a - p‖ ≤ ‖a - m‖ + ‖m - p‖ := by rw [hsplit]; exact norm_add_le _ _
    _ = ‖b - a‖ / 2 + ‖p - m‖ := by rw [ham, hmp]
    _ ≤ ‖b - a‖ / 2 + (τ - Real.sqrt (τ ^ 2 - (‖b - a‖ / 2) ^ 2)) := by
        linarith [hp]

end Federer

end Basin

end
