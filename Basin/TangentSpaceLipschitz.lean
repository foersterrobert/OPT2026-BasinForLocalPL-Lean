import Basin.LocalTangVar
import Basin.IntrinsicDist

/-!
# The tangent map is Lipschitz — Lieutier–Wintraecken, Theorem 4

  `∠(T_p S, T_q S) ≤ d_S(p,q) / τ`

for a set of reach at least `τ`, with `∠` the maximal angle and `d_S` the
intrinsic distance.  This is the statement the paper cites, and it is proved
here from (A1)–(A4) alone.

**The proof, and where it differs from Lieutier–Wintraecken's.**  LW glue their
local estimate along a *geodesic*, which forces them to invoke Menger's
existence theorem.  No minimiser is needed: the gluing works along an arbitrary
rectifiable curve in `S`, and `d_S` is by definition an infimum over such
curves, so taking the infimum afterwards gives the same statement.  Mathlib has
no geodesic theory, and this is why none is required.

The chain is:

* the local estimate `Basin.exists_local_tang_var`, available at loss `(1+ε)`
  for every `ε > 0`;
* `Basin.angLe_of_norm_sub_le`, turning it into an angle bound at the cost of
  `arcsin z` in place of `z`;
* `Basin.arcsin_le_add_cube`, `arcsin z ≤ z + z³`, so that the cost of that
  conversion vanishes as the partition refines;
* the triangle inequality `Basin.AngLe.trans`, iterated along the partition;
* `ε → 0` at fixed endpoints.

The last step is what makes the constant exactly `1` rather than `1 + ε`.
-/

noncomputable section

open scoped Topology NNReal ENNReal RealInnerProductSpace

open InnerProductGeometry

namespace Basin

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

/-! ## Two elementary facts -/

/-- `arcsin z ≤ z + z³` on `[0, 1/2]`.  The cost of reading an operator-norm
bound as an angle bound; it is quadratically small, so it disappears under
refinement. -/
theorem arcsin_le_add_cube {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 2) :
    Real.arcsin z ≤ z + z ^ 3 := by
  rcases eq_or_lt_of_le hz0 with h | h
  · rw [← h]; simp
  -- `sin 1 > 3/4`, so `arcsin z ≤ 1`
  have hsin1 : (3:ℝ) / 4 < Real.sin 1 := by
    have := Real.sin_gt_sub_cube (by norm_num : (0:ℝ) < 1)
    norm_num at this ⊢
    linarith
  have hpi : (1:ℝ) ≤ Real.pi / 2 := Real.one_le_pi_div_two
  have hθ1 : Real.arcsin z ≤ 1 := by
    rw [Real.arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ ⟨by linarith, hpi⟩]
    linarith
  have hθ0 : 0 < Real.arcsin z := Real.arcsin_pos.mpr h
  have hsinθ : Real.sin (Real.arcsin z) = z :=
    Real.sin_arcsin (by linarith) (by linarith)
  have hcube := Real.sin_gt_sub_cube hθ0
  rw [hsinθ] at hcube
  -- `z ≥ (3/4)·arcsin z`, hence `arcsin z ≤ (4/3) z`
  have hcube_le : Real.arcsin z ^ 3 ≤ Real.arcsin z := by
    have h := pow_le_pow_of_le_one hθ0.le hθ1 (by norm_num : 1 ≤ 3)
    rwa [pow_one] at h
  have hlin : 3 / 4 * Real.arcsin z ≤ z := by linarith [hcube, hcube_le]
  have h43 : Real.arcsin z ≤ 4 / 3 * z := by linarith
  -- and `(arcsin z)³/4 ≤ z³`
  have hcu : Real.arcsin z ^ 3 / 4 ≤ z ^ 3 := by
    have hpow : Real.arcsin z ^ 3 ≤ (4 / 3 * z) ^ 3 :=
      pow_le_pow_left₀ hθ0.le h43 3
    nlinarith [hpow, pow_nonneg hz0 3]
  linarith [hcube, hcu, pow_nonneg hθ0.le 3]

/-- Every projector is at angle `0` from itself. -/
theorem AngLe.refl (P : E d →L[ℝ] E d) : AngLe P P 0 := by
  constructor <;>
  · intro u hu hPu
    rw [hPu]
    have hu0 : u ≠ 0 := by
      intro h; rw [h, norm_zero] at hu; norm_num at hu
    rw [angle_self hu0]

/-- An angle bound that holds up to every positive slack holds exactly. -/
theorem angLe_of_forall_pos {P Q : E d →L[ℝ] E d} {θ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → AngLe P Q (θ + ε)) : AngLe P Q θ := by
  constructor
  · intro u hu hPu
    exact le_of_forall_pos_le_add fun ε hε => (h ε hε).1 u hu hPu
  · intro v hv hQv
    exact le_of_forall_pos_le_add fun ε hε => (h ε hε).2 v hv hQv

/-! ## Chaining along a finite sequence -/

/-- **The chain.**  A per-step angle bound proportional to the step length
telescopes to a bound proportional to the total length. -/
theorem angLe_chain (G : ReachFrame S τ ω) {c : ℝ} (hc : 0 ≤ c)
    (x : ℕ → E d) (hx : ∀ i, x i ∈ S) :
    ∀ N : ℕ, (∀ i, i < N →
        AngLe (G.tang (x i)) (G.tang (x (i + 1))) (c * ‖x (i + 1) - x i‖)) →
      AngLe (G.tang (x 0)) (G.tang (x N))
        (c * ∑ i ∈ Finset.range N, ‖x (i + 1) - x i‖) := by
  intro N
  induction N with
  | zero => intro _; simpa using AngLe.refl (G.tang (x 0))
  | succ n ih =>
      intro hstep
      have hprev := ih fun i hi => hstep i (by omega)
      have hlast := hstep n (by omega)
      have hsum : c * ∑ i ∈ Finset.range (n + 1), ‖x (i + 1) - x i‖
          = c * ∑ i ∈ Finset.range n, ‖x (i + 1) - x i‖
            + c * ‖x (n + 1) - x n‖ := by
        rw [Finset.sum_range_succ]; ring
      rw [hsum]
      exact AngLe.trans (G.tang_selfadj _ (hx 0)) (G.tang_idem _ (hx 0))
        (G.tang_selfadj _ (hx n)) (G.tang_idem _ (hx n))
        (G.tang_selfadj _ (hx (n + 1))) (G.tang_idem _ (hx (n + 1)))
        (by positivity) (by positivity) hprev hlast

set_option maxHeartbeats 1000000 in
-- the local estimate and the `arcsin` correction are instantiated inside one
-- `refine`; the budget pays for the bookkeeping
/-- **The chaining principle.**  If for every `σ > 0` the two points are joined
by a chain inside `S` with every step shorter than `σ` and total length at most
`L`, then their tangent spaces are at most `L/τ` apart.

This is the analytic core shared by both halves of the development: the path
form (Lieutier–Wintraecken, Theorem 4) supplies chains by partitioning a curve,
and the chord–arc form supplies them by dyadic refinement.  Neither needs a
geodesic. -/
theorem angLe_of_seq (G : ReachFrame S τ ω) {α : ℝ} (hα : 0 ≤ α)
    (hvar : ∀ a ∈ S, ∀ b ∈ S, ‖G.tang a - G.tang b‖ ≤ α * ‖a - b‖)
    {p q : E d} {L : ℝ} (hL0 : 0 ≤ L)
    (hseq : ∀ σ : ℝ, 0 < σ → ∃ (N : ℕ) (x : ℕ → E d),
      (∀ i, x i ∈ S) ∧ x 0 = p ∧ x N = q ∧
      (∀ i, i < N → ‖x (i + 1) - x i‖ < σ) ∧
      (∑ i ∈ Finset.range N, ‖x (i + 1) - x i‖) ≤ L) :
    AngLe (G.tang p) (G.tang q) (L / τ) := by
  have hτ : 0 < τ := G.tau_pos
  refine angLe_of_forall_pos ?_
  intro ε' hε'
  -- the slack budget `η`, and the local estimate at loss `ε = η/4`
  set η : ℝ := min (τ * ε' / (L + 1)) 8 with hηdef
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη8 : η ≤ 8 := min_le_right _ _
  have hηε : η ≤ τ * ε' / (L + 1) := min_le_left _ _
  set ε : ℝ := η / 4 with hεdef
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  obtain ⟨σ₀, hσ₀, hloc⟩ := exists_local_tang_var G hα hvar hε0
  -- shrink `σ` so that the `arcsin` correction also fits the budget
  set b : ℝ := min (1 / 2 : ℝ) (η / 4) with hbdef
  have hb0 : 0 < b := lt_min (by norm_num) (by positivity)
  have hb2 : b ≤ 1 / 2 := min_le_left _ _
  have hbη : b ≤ η / 4 := min_le_right _ _
  set σ : ℝ := min σ₀ (τ * b / (1 + ε)) with hσdef
  have hσ0 : 0 < σ := lt_min hσ₀ (by positivity)
  -- the per-step constant
  set c : ℝ := (1 + η) / τ with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  -- **the per-step bound**
  have hstepbound : ∀ p ∈ S, ∀ q ∈ S, ‖q - p‖ < σ →
      AngLe (G.tang p) (G.tang q) (c * ‖q - p‖) := by
    intro p hp q hq hpq
    have hpqσ₀ : ‖q - p‖ < σ₀ := lt_of_lt_of_le hpq (min_le_left _ _)
    have hnorm := hloc p hp q hq hpqσ₀
    set s : ℝ := ‖q - p‖ with hsdef
    have hs0 : 0 ≤ s := norm_nonneg _
    set z : ℝ := (1 + ε) / τ * s with hzdef
    have hz0 : 0 ≤ z := by rw [hzdef]; positivity
    -- `z ≤ b ≤ 1/2`
    have hzb : z ≤ b := by
      have h1 : s ≤ τ * b / (1 + ε) := le_of_lt (lt_of_lt_of_le hpq (min_le_right _ _))
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 1 + ε)] at h1
      rw [hzdef, div_mul_eq_mul_div, div_le_iff₀ hτ]
      nlinarith [h1]
    have hz2 : z ≤ 1 / 2 := le_trans hzb hb2
    -- `arcsin z ≤ z(1+z²) ≤ c·s`
    have harc : Real.arcsin z ≤ c * s := by
      have h1 : Real.arcsin z ≤ z + z ^ 3 := arcsin_le_add_cube hz0 hz2
      have hz2sq : z ^ 2 ≤ η / 8 := by nlinarith [hzb, hbη, hb2, hz0]
      have hcube : z ^ 3 ≤ z * (η / 8) := by nlinarith [hz2sq, hz0]
      have hzs : z = (1 + ε) / τ * s := hzdef
      have hfac : (1 + ε) * (1 + η / 8) ≤ 1 + η := by
        rw [hεdef]; nlinarith [hη0, hη8]
      have hfin : z + z * (η / 8) ≤ c * s := by
        have hexp : z + z * (η / 8) = ((1 + ε) * (1 + η / 8)) * s / τ := by
          rw [hzs]; field_simp
        have hexp2 : c * s = (1 + η) * s / τ := by
          rw [hcdef]; field_simp
        rw [hexp, hexp2, div_le_div_iff₀ hτ hτ]
        nlinarith [hfac, mul_nonneg hs0 hτ.le, hs0, hτ]
      linarith [h1, hcube, hfin]
    -- read the operator bound as an angle bound
    have hangle : AngLe (G.tang p) (G.tang q) (Real.arcsin z) :=
      angLe_of_norm_sub_le (G.tang_selfadj p hp) (G.tang_idem p hp)
        (G.tang_selfadj q hq) (G.tang_idem q hq) (by linarith) hnorm
    exact hangle.mono harc
  -- the chain supplied by hypothesis
  obtain ⟨N, x, hx, hx0, hxN, hclose, hsum⟩ := hseq σ hσ0
  have hchain := angLe_chain G hc0 x hx N (fun i hi =>
    hstepbound (x i) (hx i) (x (i + 1)) (hx (i + 1)) (hclose i hi))
  rw [hx0, hxN] at hchain
  refine hchain.mono ?_
  have hcL : c * ∑ i ∈ Finset.range N, ‖x (i + 1) - x i‖ ≤ c * L :=
    mul_le_mul_of_nonneg_left hsum hc0
  have hfin : c * L ≤ L / τ + ε' := by
    rw [hcdef]
    have hkey : η * L / τ ≤ ε' := by
      have h1 : η * L ≤ (τ * ε' / (L + 1)) * L :=
        mul_le_mul_of_nonneg_right hηε hL0
      rw [div_le_iff₀ hτ]
      have h2 : (τ * ε' / (L + 1)) * L ≤ τ * ε' := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith [hL0, hτ, hε'.le]
      linarith [h1, h2]
    have hrw : (1 + η) / τ * L = L / τ + η * L / τ := by field_simp
    rw [hrw]
    linarith [hkey]
  linarith [hcL, hfin]

set_option maxHeartbeats 1000000 in
-- the partition is rebuilt at every `σ`; the budget pays for the bookkeeping
/-- **Lieutier–Wintraecken, Theorem 4, along a given curve.**  If a continuous
curve inside `S` runs from `p` to `q` and has length at most `L`, then the
tangent spaces at its endpoints are at most `L/τ` apart.

No minimizing geodesic is used: any rectifiable curve will do, which is what
lets the statement be read off against the infimum defining `d_S`. -/
theorem angLe_of_path (G : ReachFrame S τ ω) {α : ℝ} (hα : 0 ≤ α)
    (hvar : ∀ a ∈ S, ∀ b ∈ S, ‖G.tang a - G.tang b‖ ≤ α * ‖a - b‖)
    {γ : ℝ → E d} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hmaps : Set.MapsTo γ (Set.Icc 0 1) S)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLvar : eVariationOn γ (Set.Icc 0 1) ≤ ENNReal.ofReal L) :
    AngLe (G.tang (γ 0)) (G.tang (γ 1)) (L / τ) := by
  refine angLe_of_seq G hα hvar hL0 ?_
  intro σ hσ0
  -- **the partition**
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) σ hσ0
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : 0 < (N : ℝ) := lt_trans (by positivity) hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN0
  set u : ℕ → ℝ := fun i => min ((i : ℝ) / N) 1 with hudef
  have hu_mem : ∀ i, u i ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    refine ⟨le_min (by positivity) (by norm_num), min_le_right _ _⟩
  have hu_mono : Monotone u := by
    intro i j hij
    exact min_le_min (by gcongr) le_rfl
  set x : ℕ → E d := fun i => γ (u i) with hxdef
  have hx : ∀ i, x i ∈ S := fun i => hmaps (hu_mem i)
  have hu_lt : ∀ i, i < N → u i = (i : ℝ) / N ∧ u (i + 1) = ((i : ℝ) + 1) / N := by
    intro i hi
    have h1 : (i : ℝ) / N ≤ 1 := by
      rw [div_le_one hN0]; exact_mod_cast le_of_lt hi
    have h2 : ((i : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hN0]; exact_mod_cast hi
    refine ⟨min_eq_left h1, ?_⟩
    rw [hudef]
    push_cast
    exact min_eq_left h2
  -- consecutive partition points are close
  have hclose : ∀ i, i < N → ‖x (i + 1) - x i‖ < σ := by
    intro i hi
    obtain ⟨he1, he2⟩ := hu_lt i hi
    have hdistu : dist (u (i + 1)) (u i) < δ := by
      rw [he1, he2, Real.dist_eq]
      have : ((i : ℝ) + 1) / N - (i : ℝ) / N = 1 / N := by field_simp; ring
      rw [this, abs_of_pos (by positivity)]
      rw [div_lt_iff₀ hN0]
      rw [div_lt_iff₀ hδ0] at hN
      linarith [hN]
    have := hδ (u (i + 1)) (hu_mem (i + 1)) (u i) (hu_mem i) hdistu
    rwa [dist_eq_norm] at this
  refine ⟨N, x, hx, ?_, ?_, hclose, ?_⟩
  · rw [hxdef]; norm_num [hudef]
  · rw [hxdef, hudef]
    simp only
    rw [div_self hNne, min_self]
  · -- the partition sum is at most the length
    have hvar_le := eVariationOn.sum_le (f := γ) (n := N) hu_mono hu_mem
    have heq : ∀ i ∈ Finset.range N,
        edist (γ (u (i + 1))) (γ (u i)) = ENNReal.ofReal ‖x (i + 1) - x i‖ := by
      intro i _
      rw [edist_dist, dist_eq_norm]
    rw [Finset.sum_congr rfl heq, ← ENNReal.ofReal_sum_of_nonneg
      (fun i _ => norm_nonneg _)] at hvar_le
    exact (ENNReal.ofReal_le_ofReal_iff hL0).mp (le_trans hvar_le hLvar)

/-- **Lieutier–Wintraecken, Theorem 4.**

  `∠(T_p S, T_q S) ≤ d_S(p,q) / τ`

stated against any real upper bound `L` for the intrinsic distance, which is
how it is used: the chord–arc bound supplies such an `L`, and `d_S` itself is
never needed in closed form.

The infimum is taken here, at the very end: for each `ε > 0` the definition of
`d_S` produces *some* path shorter than `L + ε`, `angLe_of_path` glues along it,
and `ε → 0` finishes.  No minimizing geodesic is ever constructed. -/
theorem angLe_intrinsic (G : ReachFrame S τ ω) {α : ℝ} (hα : 0 ≤ α)
    (hvar : ∀ a ∈ S, ∀ b ∈ S, ‖G.tang a - G.tang b‖ ≤ α * ‖a - b‖)
    {p q : E d} {L : ℝ} (hL0 : 0 ≤ L)
    (hd : Federer.intrinsicEDist S p q ≤ ENNReal.ofReal L) :
    AngLe (G.tang p) (G.tang q) (L / τ) := by
  have hτ : 0 < τ := G.tau_pos
  refine angLe_of_forall_pos ?_
  intro ε' hε'
  set ε : ℝ := τ * ε' with hεdef
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  -- some path is shorter than `L + ε`
  have hlt : Federer.intrinsicEDist S p q < ENNReal.ofReal (L + ε) := by
    refine lt_of_le_of_lt hd ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨γ, hcont, hmaps, h0, h1, hlen⟩ :=
    Federer.exists_path_of_intrinsicEDist_lt hlt
  have hmain := angLe_of_path G hα hvar hcont hmaps (by linarith : (0:ℝ) ≤ L + ε)
    (le_of_lt hlen)
  rw [h0, h1] at hmain
  refine hmain.mono (le_of_eq ?_)
  rw [hεdef, add_div, mul_div_cancel_left₀ ε' (ne_of_gt hτ)]

end Basin

end
