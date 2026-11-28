import Basin.ChordArcLimit
import Basin.TangentSpaceLipschitz

/-!
# The sharp tangent-space variation bound (R2)

  `‖P_p - P_q‖ ≤ ‖p - q‖ / τ`,

with the constant exactly `1`, proved from `HasReachAtLeast` and (A2)–(A4).

This is the composite the paper cites, assembled in the paper's own order:

1. **Boissonnat–Lieutier–Wintraecken, Lemma 3**
   (`Basin.Federer.intrinsicEDist_le_arcOf`) bounds the *intrinsic* distance,
   `d_S(p,q) ≤ 2τ·arcsin(‖p-q‖/(2τ))`.  In particular `d_S(p,q) < ∞`, so `p` and
   `q` are joined by a path inside `S` — the "same connected component" step of
   the printed proof.
2. **Lieutier–Wintraecken, Theorem 4** (`Basin.angLe_intrinsic`) turns that into
   the angle bound `∠(T_p,T_q) ≤ d_S(p,q)/τ`.
3. The **double-angle identity** turns `∠(T_p,T_q) ≤ 2·arcsin(‖p-q‖/(2τ))` into
   (R2).

Both cited theorems are proved here from the ground up, and both go through
`Basin.angLe_of_seq`, the chaining principle: to bound the angle by `L/τ` it
suffices to join `p` to `q`, for every `σ > 0`, by a chain inside `S` with steps
shorter than `σ` and total length at most `L`.  Lieutier–Wintraecken supply such
chains by partitioning a curve (`Basin.angLe_of_path`);
Boissonnat–Lieutier–Wintraecken supply the curve itself, as the limit of the
dyadic refinements whose polygonal arc length their Lemma 3
(`Basin.Federer.arcOf_add_le`) controls.  Neither needs a geodesic.

The last step is lossless:

  `‖P_p - P_q‖ = sin ∠ ≤ sin(2 arcsin u) = 2u√(1-u²) ≤ 2u = ‖p-q‖/τ`.

It is this identity — rather than the cruder `sin θ ≤ θ` followed by a bound on
`arcsin` — that makes the constant exactly `1`, with `√(1-u²)` to spare.
-/

noncomputable section

open scoped Topology NNReal RealInnerProductSpace

namespace Basin

open Federer

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

/-- **The tangent-space variation bound, composed.**

  `∠(T_p S, T_q S) ≤ 2·arcsin(‖p - q‖ / (2τ))`

— Boissonnat–Lieutier–Wintraecken's Lemma 3 fed into Lieutier–Wintraecken's
Theorem 4, both proved from the ground up in this development, in the order the
paper prints them.  `∠` is the maximal angle of `Basin.AngLe`. -/
theorem angLe_le_two_arcsin (G : ReachFrame S τ ω)
    (hreach : HasReachAtLeast S τ) {α : ℝ} (hα : 0 ≤ α)
    (hvar : ∀ a ∈ S, ∀ b ∈ S, ‖G.tang a - G.tang b‖ ≤ α * ‖a - b‖)
    {p q : E d} (hp : p ∈ S) (hq : q ∈ S) (hpq : ‖q - p‖ ≤ τ / 2) :
    AngLe (G.tang p) (G.tang q) (2 * Real.arcsin (‖q - p‖ / (2 * τ))) := by
  have hτ : 0 < τ := G.tau_pos
  -- the chord–arc theorem, in the intrinsic distance
  have hchord : intrinsicEDist S p q ≤ ENNReal.ofReal (arcOf τ ‖q - p‖) :=
    intrinsicEDist_le_arcOf hreach hp hq hpq
  -- Lieutier–Wintraecken read against that bound
  have h := angLe_intrinsic G hα hvar (arcOf_nonneg hτ (norm_nonneg _)) hchord
  have hθ : arcOf τ ‖q - p‖ / τ = 2 * Real.arcsin (‖q - p‖ / (2 * τ)) := by
    rw [arcOf]; field_simp
  rwa [hθ] at h

/-- **(R2), sharp.**  `‖P_p - P_q‖ ≤ ‖p - q‖/τ`, with the constant exactly `1`. -/
theorem norm_tang_sub_le_sharp (G : ReachFrame S τ ω)
    (hreach : HasReachAtLeast S τ) {α : ℝ} (hα : 0 ≤ α)
    (hvar : ∀ a ∈ S, ∀ b ∈ S, ‖G.tang a - G.tang b‖ ≤ α * ‖a - b‖)
    {p q : E d} (hp : p ∈ S) (hq : q ∈ S) (hpq : ‖q - p‖ ≤ τ / 2) :
    ‖G.tang p - G.tang q‖ ≤ ‖q - p‖ / τ := by
  have hτ : 0 < τ := G.tau_pos
  have hangle := angLe_le_two_arcsin G hreach hα hvar hp hq hpq
  set u : ℝ := ‖q - p‖ / (2 * τ) with hudef
  have hu0 : 0 ≤ u := by rw [hudef]; positivity
  have hu4 : u ≤ 1 / 4 := by
    rw [hudef, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- `2 arcsin u ≤ π/2`
  have harc4 : Real.arcsin u ≤ Real.pi / 4 := by
    have h1 : Real.arcsin u ≤ Real.arcsin (1 / 4) := Real.arcsin_le_arcsin hu4
    have h2 : Real.arcsin (1 / 4 : ℝ) ≤ Real.pi / 4 := by
      rw [Real.arcsin_le_iff_le_sin ⟨by norm_num, by norm_num⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        Real.sin_pi_div_four]
      have h2le : (1:ℝ) ≤ Real.sqrt 2 := by
        rw [show (1:ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    linarith
  have harc0 : 0 ≤ Real.arcsin u := Real.arcsin_nonneg.mpr hu0
  -- the operator norm is the sine of the angle
  have hnorm := norm_sub_le_sin_of_angLe (G.tang_selfadj p hp) (G.tang_idem p hp)
    (G.tang_selfadj q hq) (G.tang_idem q hq) (by linarith) (by linarith) hangle
  refine le_trans hnorm ?_
  -- **the double-angle identity**, which is where the sharp `1` comes from
  have hsin : Real.sin (2 * Real.arcsin u)
      = 2 * u * Real.cos (Real.arcsin u) := by
    rw [Real.sin_two_mul, Real.sin_arcsin (by linarith) (by linarith)]
  rw [hsin, Real.cos_arcsin]
  have hcos1 : Real.sqrt (1 - u ^ 2) ≤ 1 := by
    have h := Real.sqrt_le_sqrt (show 1 - u ^ 2 ≤ (1:ℝ) by nlinarith [sq_nonneg u])
    rwa [Real.sqrt_one] at h
  have h2u : 2 * u = ‖q - p‖ / τ := by rw [hudef]; field_simp
  calc 2 * u * Real.sqrt (1 - u ^ 2) ≤ 2 * u * 1 := by
        exact mul_le_mul_of_nonneg_left hcos1 (by linarith)
    _ = ‖q - p‖ / τ := by rw [mul_one, h2u]

end Basin

end
