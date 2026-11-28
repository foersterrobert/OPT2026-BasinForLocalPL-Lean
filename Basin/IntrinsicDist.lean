import Basin.Reach

/-!
# The intrinsic distance inside a set

`d_S(a,b)`, the infimum of the lengths of continuous paths from `a` to `b` that
stay inside `S`.  This is the distance in which Lieutier–Wintraecken state their
tangent-variation bound and Boissonnat–Lieutier–Wintraecken state their metric
characterization of the reach, so the development needs it verbatim.

Length is Mathlib's `eVariationOn` — the supremum of `∑ ‖γ(tᵢ₊₁) - γ(tᵢ)‖` over
monotone samples — which is the right notion here: no rectifiability, no
parametrization by arc length, and no differentiability is assumed of the paths.

The API is deliberately thin.  One fact is used downstream:

* `exists_path_of_intrinsicEDist_lt` — below any strict upper bound for `d_S`
  there is an actual path.  This is what the tangent-variation bound (LW
  Lem. 35) consumes: it glues local estimates along *some* path, and takes the
  infimum afterwards.  No minimizer is ever produced, so Menger's geodesic
  existence theorem is not required anywhere in this development.
-/

noncomputable section

open scoped Topology NNReal ENNReal

namespace Basin

namespace Federer

variable {d : ℕ} {S : Set (E d)}

/-- The set of lengths of continuous paths inside `S` running from `a` to `b`,
each parametrized on `[0,1]`. -/
def pathLengthSet (S : Set (E d)) (a b : E d) : Set ℝ≥0∞ :=
  {L | ∃ γ : ℝ → E d,
        ContinuousOn γ (Set.Icc 0 1) ∧
        Set.MapsTo γ (Set.Icc 0 1) S ∧
        γ 0 = a ∧ γ 1 = b ∧
        eVariationOn γ (Set.Icc 0 1) = L}

/-- **The intrinsic distance `d_S`.**  The infimum of the lengths of continuous
paths inside `S` joining the two points; `⊤` when no such path exists, which is
Lieutier–Wintraecken's convention `d_S = ∞` for points in different components. -/
def intrinsicEDist (S : Set (E d)) (a b : E d) : ℝ≥0∞ :=
  sInf (pathLengthSet S a b)

/-- **Below a strict upper bound for `d_S` there is an actual path.**  This is
how the tangent-variation bound consumes `d_S`: no minimizing geodesic is
needed, only a path shorter than the bound at hand. -/
theorem exists_path_of_intrinsicEDist_lt {a b : E d} {c : ℝ≥0∞}
    (h : intrinsicEDist S a b < c) :
    ∃ γ : ℝ → E d,
      ContinuousOn γ (Set.Icc 0 1) ∧
      Set.MapsTo γ (Set.Icc 0 1) S ∧
      γ 0 = a ∧ γ 1 = b ∧
      eVariationOn γ (Set.Icc 0 1) < c := by
  rw [intrinsicEDist, sInf_lt_iff] at h
  obtain ⟨L, ⟨γ, hcont, hmaps, h0, h1, hL⟩, hLc⟩ := h
  exact ⟨γ, hcont, hmaps, h0, h1, by rw [hL]; exact hLc⟩

end Federer

end Basin

end
