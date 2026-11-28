import Basin.MorseBottBridge

/-!
# A crude tangent-space variation bound from (A2)–(A4)

The frame-rotation estimate

`‖P_p - P_q‖ ≤ (L_H/μ)·‖p - q‖`   for `p, q ∈ S`,

proved from (A2)–(A4) alone.  Its constant is `L_H/μ`, not the `1/τ₀` of (R2), so it only
makes the chart of `Basin/Chart.lean` exist; (R2) itself is `Basin.norm_tang_sub_le_sharp`.

The argument is a Davis–Kahan bound with the spectral gap supplied by
(P2).  For `p, q ∈ S` write `H_p = ∇²f(p)`, `P = P_p`,
`Q = P_q`.  Two facts drive it, and (P1)–(P2) supplies both:

* `T_pS = ker H_p` (`Basin.hess_apply_tang_eq_zero`) — the Morse–Bott tangent
  space *is* the kernel of the Hessian, so no symmetry argument is needed;
* `μ‖n‖ ≤ ‖H_p n‖` for `n ⟂ T_pS` (`Basin.norm_hess_ge_of_tang_zero`), from
  (P2) and Cauchy–Schwarz.

Then for a unit `u ∈ T_qS`, `H_p u = (H_p - H_q)u` has norm at most
`L_H‖p-q‖`, while `H_p u = H_p(u - Pu)` and `μ‖u - Pu‖ ≤ ‖H_p(u-Pu)‖`; so
`‖(1-P)Q‖ ≤ (L_H/μ)‖p-q‖`, and symmetrically `‖(1-Q)P‖`.  Self-adjointness of
`P` and `Q` turns the second into `‖P(1-Q)‖`, and
`P - Q = P(1-Q) - (1-P)Q` finishes.
-/

noncomputable section

open scoped Topology NNReal RealInnerProductSpace

namespace Basin

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

/-! ## The two spectral inputs, at the frame's tangent projector -/

section Frame

variable {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {L : ℝ≥0} {mu LH : ℝ}

/-- **The spectral gap, in operator form.**  `μ‖n‖ ≤ ‖∇²f(p)n‖` for `n ⟂ T_pS`,
by (P2) and Cauchy–Schwarz. -/
theorem norm_hess_ge_of_tang_zero (G : ReachFrame S τ ω)
    (hnh : ∀ p ∈ S, ∀ u : E d, G.tang p u = 0 → mu * ‖u‖ ^ 2 ≤ ⟪H p u, u⟫)
    {p : E d} (hp : p ∈ S) {n : E d} (hn : G.tang p n = 0) :
    mu * ‖n‖ ≤ ‖H p n‖ := by
  rcases eq_or_ne n 0 with rfl | hne
  · simp
  have hnpos : 0 < ‖n‖ := norm_pos_iff.mpr hne
  have h1 : mu * ‖n‖ ^ 2 ≤ ⟪H p n, n⟫ := hnh p hp n hn
  have h2 : ⟪H p n, n⟫ ≤ ‖H p n‖ * ‖n‖ := real_inner_le_norm _ _
  have : mu * ‖n‖ * ‖n‖ ≤ ‖H p n‖ * ‖n‖ := by nlinarith
  exact le_of_mul_le_mul_right this hnpos

end Frame

/-! ## The gap between two orthogonal projections

`‖P - Q‖` is the **maximum** of the two one-sided gaps, not their sum: the
decomposition `(P-Q)x = P(x - Qx) - (Qx - P(Qx))` is *orthogonal*, the first
term lying in `range P` and the second in `range P^⊥`.  This is worth a factor
`2` in (R2), and hence in the curvature entry of the radius. -/

/-- For an orthogonal projection `P`, `‖P y‖² = ⟪y, P y⟫`. -/
theorem inner_self_proj {P : E d →L[ℝ] E d}
    (hs : ∀ u v : E d, ⟪P u, v⟫ = ⟪u, P v⟫) (hi : ∀ u : E d, P (P u) = P u) (y : E d) :
    ‖P y‖ ^ 2 = ⟪y, P y⟫ := by
  rw [← real_inner_self_eq_norm_sq, hs y (P y), hi]

/-- **The dual one-sided bound.**  If `‖v - Q v‖ ≤ b‖v‖` on `range P`, then
`‖P y‖ ≤ b‖y‖` on `ker Q`.  This is `‖P Q^⊥‖ = ‖Q^⊥ P‖`, proved by hand. -/
theorem norm_proj_le_of_dual {P Q : E d →L[ℝ] E d}
    (hPs : ∀ u v : E d, ⟪P u, v⟫ = ⟪u, P v⟫) (hPi : ∀ u : E d, P (P u) = P u)
    (hQs : ∀ u v : E d, ⟪Q u, v⟫ = ⟪u, Q v⟫)
    {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ v : E d, P v = v → ‖v - Q v‖ ≤ b * ‖v‖)
    {y : E d} (hy : Q y = 0) : ‖P y‖ ≤ b * ‖y‖ := by
  rcases eq_or_ne (P y) 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have hpos : 0 < ‖P y‖ := norm_pos_iff.mpr h0
  have hQ0 : ⟪y, Q (P y)⟫ = 0 := by rw [← hQs y (P y), hy, inner_zero_left]
  have hkey : ‖P y‖ ^ 2 ≤ ‖y‖ * (b * ‖P y‖) := by
    rw [inner_self_proj hPs hPi y]
    have hsplit : ⟪y, P y⟫ = ⟪y, P y - Q (P y)⟫ := by
      rw [inner_sub_right, hQ0, sub_zero]
    rw [hsplit]
    exact le_trans (real_inner_le_norm _ _)
      (mul_le_mul_of_nonneg_left (hb (P y) (hPi y)) (norm_nonneg y))
  nlinarith [hkey, hpos]

/-- **The gap between two orthogonal projections is the max, not the sum.**
`(P-Q)x = P(x-Qx) - (Qx - P(Qx))` is an *orthogonal* decomposition, so the two
one-sided gaps combine by Pythagoras against the Pythagoras of `Q`. -/
theorem norm_proj_sub_le_max {P Q : E d →L[ℝ] E d}
    (hPs : ∀ u v : E d, ⟪P u, v⟫ = ⟪u, P v⟫) (hPi : ∀ u : E d, P (P u) = P u)
    (hQs : ∀ u v : E d, ⟪Q u, v⟫ = ⟪u, Q v⟫) (hQi : ∀ u : E d, Q (Q u) = Q u)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ u : E d, Q u = u → ‖u - P u‖ ≤ a * ‖u‖)
    (hB : ∀ v : E d, P v = v → ‖v - Q v‖ ≤ b * ‖v‖) :
    ‖P - Q‖ ≤ max a b := by
  have hM : (0:ℝ) ≤ max a b := le_max_of_le_left ha
  refine ContinuousLinearMap.opNorm_le_bound _ hM ?_
  intro x
  set y : E d := x - Q x with hy
  have hQy : Q y = 0 := by rw [hy, map_sub, hQi, sub_self]
  have hsplit : (P - Q) x = P y - (Q x - P (Q x)) := by
    simp only [sub_apply, hy, map_sub]; abel
  have horth : ⟪P y, Q x - P (Q x)⟫ = 0 := by
    rw [hPs y (Q x - P (Q x)), map_sub, hPi, sub_self, inner_zero_right]
  have hpyth : ‖(P - Q) x‖ ^ 2 = ‖P y‖ ^ 2 + ‖Q x - P (Q x)‖ ^ 2 := by
    rw [hsplit, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_sub_sub_self]
    have h2 : ⟪Q x - P (Q x), P y⟫ = 0 := by rw [real_inner_comm]; exact horth
    rw [horth, h2]; ring
  have h1 : ‖P y‖ ≤ b * ‖y‖ := norm_proj_le_of_dual hPs hPi hQs hb hB hQy
  have h2 : ‖Q x - P (Q x)‖ ≤ a * ‖Q x‖ := hA (Q x) (hQi x)
  have hQpyth : ‖x‖ ^ 2 = ‖Q x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [hy]; exact pythagorean_proj Q hQs hQi x
  -- each piece against `max a b`
  have e1 : ‖P y‖ ^ 2 ≤ (max a b) ^ 2 * ‖y‖ ^ 2 := by
    have : ‖P y‖ ≤ max a b * ‖y‖ :=
      le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right a b) (norm_nonneg _))
    nlinarith [norm_nonneg (P y), norm_nonneg y, mul_nonneg hM (norm_nonneg y)]
  have e2 : ‖Q x - P (Q x)‖ ^ 2 ≤ (max a b) ^ 2 * ‖Q x‖ ^ 2 := by
    have : ‖Q x - P (Q x)‖ ≤ max a b * ‖Q x‖ :=
      le_trans h2 (mul_le_mul_of_nonneg_right (le_max_left a b) (norm_nonneg _))
    nlinarith [norm_nonneg (Q x - P (Q x)), norm_nonneg (Q x),
      mul_nonneg hM (norm_nonneg (Q x))]
  have hsq : ‖(P - Q) x‖ ^ 2 ≤ (max a b * ‖x‖) ^ 2 := by
    rw [hpyth, mul_pow, hQpyth]; linarith
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg hM (norm_nonneg x))] at hroot

/-! ## (R2) -/

section Variation

variable {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {L : ℝ≥0} {mu LH : ℝ}

/-- **The one-sided bound.**  For `u` in the range of `P_q`,
`‖u - P_p u‖ ≤ (L_H/μ)‖p-q‖‖u‖`. -/
theorem norm_sub_tang_le (G : ReachFrame S τ ω)
    (hker : ∀ p ∈ S, ∀ x : E d, H p (G.tang p x) = 0)
    (hnh : ∀ p ∈ S, ∀ u : E d, G.tang p u = 0 → mu * ‖u‖ ^ 2 ≤ ⟪H p u, u⟫)
    (hLH : 0 ≤ LH)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω, ‖H x - H z‖ ≤ LH * ‖x - z‖)
    (hmu : 0 < mu) {p : E d} (hp : p ∈ S) {q : E d} (hq : q ∈ S) (x : E d) :
    ‖G.tang q x - G.tang p (G.tang q x)‖ ≤ LH / mu * ‖p - q‖ * ‖x‖ := by
  have hω : 0 < ω := G.om_pos
  have hpU : p ∈ halfTube S ω := mem_halfTube_of_mem hω hp
  have hqU : q ∈ halfTube S ω := mem_halfTube_of_mem hω hq
  set u : E d := G.tang q x with hu
  set n : E d := u - G.tang p u with hn
  -- `n ⟂ T_pS`
  have hPn : G.tang p n = 0 := by
    rw [hn, map_sub, G.tang_idem p hp, sub_self]
  -- `∇²f(p) n = ∇²f(p) u = (∇²f(p) - ∇²f(q)) u`
  have hHn : H p n = (H p - H q) u := by
    have h1 : H p (G.tang p u) = 0 := hker p hp u
    have h2 : H q u = 0 := by rw [hu]; exact hker q hq x
    rw [hn, map_sub, h1, sub_zero, sub_apply, h2, sub_zero]
  -- `‖u‖ ≤ ‖x‖`
  have hux : ‖u‖ ≤ ‖x‖ := by
    have h := G.tang_ortho hq x
    nlinarith [norm_nonneg (G.tang q x), norm_nonneg (x - G.tang q x), norm_nonneg x]
  have hbound : ‖H p n‖ ≤ LH * ‖p - q‖ * ‖x‖ := by
    rw [hHn]
    calc ‖(H p - H q) u‖ ≤ ‖H p - H q‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (LH * ‖p - q‖) * ‖x‖ := by
          refine mul_le_mul (hHlip p hpU q hqU) hux (norm_nonneg _) ?_
          exact mul_nonneg hLH (norm_nonneg _)
      _ = LH * ‖p - q‖ * ‖x‖ := by ring
  have hgap := norm_hess_ge_of_tang_zero G hnh hp hPn
  have : mu * ‖n‖ ≤ LH * ‖p - q‖ * ‖x‖ := le_trans hgap hbound
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hmu]
  nlinarith

/-- **The crude frame rotation.**
`‖P_p - P_q‖ ≤ (L_H/μ)‖p-q‖`, from (A2)–(A4) alone.  This is *not* (R2): its
constant is `L_H/μ`, and it enters only as the crude input that makes the chart
of `Basin/GraphChart.lean` exist. -/
theorem tang_var_of_pl (G : ReachFrame S τ ω)
    (hspec : ∀ p ∈ S, Federer.OrthogonalProjectionOntoFedererTangentCone S p (G.tang p))
    (hS : S = argminSet f) (hbdd : BddBelow (Set.range f))
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    (hLH : 0 ≤ LH)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω, ‖H x - H z‖ ≤ LH * ‖x - z‖)
    (hmu : 0 < mu)
    (hPL : ∀ x ∈ halfTube S ω, 2 * mu * (f x - fStar f) ≤ ‖gradient f x‖ ^ 2) :
    ∀ p ∈ S, ∀ q ∈ S, ‖G.tang p - G.tang q‖ ≤ LH / mu * ‖p - q‖ := by
  have hker := hess_apply_tang_eq_zero (H := H) (LH := LH) (mu := mu) G hspec hS hbdd
    hf_diff hHess hHlip hmu hPL
  have hnh := normalhess_of_pl (H := H) (LH := LH) (mu := mu) G hspec hS hbdd hf_diff
    hHess hHlip hmu hPL
  intro p hp q hq
  set c : ℝ := LH / mu * ‖p - q‖ with hcdef
  have hc0 : 0 ≤ c := by
    rw [hcdef]; exact mul_nonneg (div_nonneg hLH hmu.le) (norm_nonneg _)
  have hA : ∀ u : E d, G.tang q u = u → ‖u - G.tang p u‖ ≤ c * ‖u‖ := by
    intro u hu
    have h := norm_sub_tang_le G hker hnh hLH hHlip hmu hp hq u
    rw [hu] at h
    rw [hcdef, mul_assoc] at *
    exact h
  have hB : ∀ v : E d, G.tang p v = v → ‖v - G.tang q v‖ ≤ c * ‖v‖ := by
    intro v hv
    have h := norm_sub_tang_le G hker hnh hLH hHlip hmu hq hp v
    rw [hv, norm_sub_rev q p] at h
    rw [hcdef, mul_assoc] at *
    exact h
  have hmax := norm_proj_sub_le_max (G.tang_selfadj p hp) (G.tang_idem p hp)
    (G.tang_selfadj q hq) (G.tang_idem q hq) hc0 hc0 hA hB
  rwa [max_self] at hmax

end Variation

end Basin

end
