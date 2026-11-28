import Basin.MorseBott.PLImpliesMB
import Basin.Smooth
import Basin.Reach

/-!
# (P1)–(P2) of the paper, from Rebjock–Boumal

The paper quotes one structural fact about the minimizer set, its
(P1)–(P2): at every `p ∈ S = argmin f`, the set `S` is a `C¹` submanifold near
`p` whose tangent space is `ker ∇²f(p)`, and `∇²f(p) ⪰ μ` on the orthogonal
complement of that tangent space.  This is the local Morse–Bott property, and
it is Corollary 2.17 of Rebjock and Boumal.

The paper cites it.  Here it is *proved*: `Basin/MorseBott/` is a from-scratch
formalization of that corollary, and this file is the bridge between its
vocabulary and the vocabulary the basin proof runs in.  The bridge has three
jobs.

* **Regularity.**  The basin theorem's smoothness hypotheses are the pointwise
  data `f` differentiable on `U`, `∇f` differentiable at each point of `U` with
  derivative field `H`, and `H` Lipschitz on `U`.  On an open `U` that is
  exactly `f ∈ C²(U)`, and `Basin.contDiffAt_two_of_hessData` performs the
  translation.
* **The two solution sets agree.**  Rebjock–Boumal's `S` is the set of local
  minimizers at the level `f(p)`; ours is `argmin f`.  At a *global* minimizer
  `p` the two sets are equal, not merely equal near `p`
  (`Basin.localMinSet_eq_argminSet`).
* **Federer's tangent cone is the manifold's tangent space.**  The basin proof
  reads (R1) through Federer's tangent cone, so the `C¹`-graph structure has to
  be converted into a statement about that cone
  (`Basin.federerTangentConeAt_iff_mem_of_localSubmanifold`).  This is the
  standard identification, and it is where the graph's two normalizations
  `φ(0) = 0` and `Dφ(0) = 0` are spent.

The two exports are the two halves of (P1)–(P2), in the form the rest of
the development consumes them: `Basin.tangent_exists_of_pl` (part (i): the
tangent cone is a linear subspace, so the orthogonal projector onto it exists)
and `Basin.normalhess_of_pl` (part (ii): the normal Hessian bound
(P2)).
-/

noncomputable section

open Metric InnerProductSpace Submodule
open scoped Topology NNReal RealInnerProductSpace

namespace Basin

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

/-! ## The Riesz identification, as a continuous linear map

`gradient f x` is by definition the Riesz representative of `fderiv ℝ f x`, so
`fderiv ℝ f` is `toDualCLM ∘ gradient f` — an identity, not a hypothesis.  It is
what turns the derivative field `H` of `gradient f` into the second Fréchet
derivative that Rebjock–Boumal's statement is phrased with. -/

/-- The Riesz isomorphism `v ↦ ⟪v,·⟫`, as a continuous linear map. -/
def toDualCLM (d : ℕ) : E d →L[ℝ] (E d →L[ℝ] ℝ) :=
  (InnerProductSpace.toDual ℝ (E d)).toContinuousLinearEquiv.toContinuousLinearMap

theorem fderiv_eq_toDualCLM (f : E d → ℝ) :
    fderiv ℝ f = fun x => toDualCLM d (gradient f x) := by
  funext x
  simp [toDualCLM, gradient]

/-- The second Fréchet derivative of `f`, from the derivative field of the
gradient. -/
theorem hasFDerivAt_fderiv_of_hessData {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)}
    {x : E d} (hx : HasFDerivAt (gradient f) (H x) x) :
    HasFDerivAt (fderiv ℝ f)
      ((ContinuousLinearMap.compL ℝ (E d) (E d) ((E d) →L[ℝ] ℝ)) (toDualCLM d) (H x)) x := by
  have h := (toDualCLM d).hasFDerivAt.comp x hx
  rw [fderiv_eq_toDualCLM]
  exact h

/-- **`f` is `C²` on an open set on which `∇f` has a continuous derivative
field.**  This is the exact content of the basin theorem's (A3)–(A4): on an
open `U`, "`f` differentiable, `∇f` differentiable with Lipschitz derivative"
*is* "`f` is `C²`". -/
theorem contDiffAt_two_of_hessData {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)}
    {U : Set (E d)} (hU : IsOpen U)
    (hf_diff : DifferentiableOn ℝ f U)
    (hHess : ∀ x ∈ U, HasFDerivAt (gradient f) (H x) x)
    (hHcont : ContinuousOn H U)
    {p : E d} (hp : p ∈ U) : ContDiffAt ℝ 2 f p := by
  have hUn : U ∈ 𝓝 p := hU.mem_nhds hp
  have hstep2 : ContDiffAt ℝ 1 (fderiv ℝ f) p := by
    have h1 : (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 := by norm_num
    rw [h1, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun x =>
      (ContinuousLinearMap.compL ℝ (E d) (E d) ((E d) →L[ℝ] ℝ)) (toDualCLM d) (H x),
      ⟨U, hUn, fun x hx => hasFDerivAt_fderiv_of_hessData (hHess x hx)⟩, ?_⟩
    simp only [Nat.cast_zero]
    rw [contDiffAt_zero]
    exact ⟨U, hUn,
      (ContinuousLinearMap.compL ℝ (E d) (E d) ((E d) →L[ℝ] ℝ)
        (toDualCLM d)).continuous.comp_continuousOn hHcont⟩
  have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := by norm_num
  rw [h2, contDiffAt_succ_iff_hasFDerivAt]
  exact ⟨fderiv ℝ f,
    ⟨U, hUn, fun x hx => ((hf_diff x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt⟩,
    by simpa using hstep2⟩

/-- The Hessian bilinear form of Rebjock–Boumal is the derivative field `H`,
read through the Riesz identification. -/
theorem morseBott_hessian_apply {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)}
    {U : Set (E d)}
    (hHess : ∀ x ∈ U, HasFDerivAt (gradient f) (H x) x)
    {p : E d} (hp : p ∈ U) (v w : E d) :
    MorseBott.hessian f p v w = ⟪H p v, w⟫ := by
  have h : fderiv ℝ (fderiv ℝ f) p
      = (ContinuousLinearMap.compL ℝ (E d) (E d) ((E d) →L[ℝ] ℝ)) (toDualCLM d) (H p) :=
    (hasFDerivAt_fderiv_of_hessData (hHess p hp)).fderiv
  change fderiv ℝ (fderiv ℝ f) p v w = _
  rw [h]
  rfl

/-- The kernel of the Hessian *form* is the kernel of the Hessian *operator*.
No symmetry is used: the form's kernel is by definition the set of `v` with
`⟪H p v, ·⟫ = 0`, i.e. `H p v = 0`. -/
theorem mem_morseBott_hessianKer_iff {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)}
    {U : Set (E d)}
    (hHess : ∀ x ∈ U, HasFDerivAt (gradient f) (H x) x)
    {p : E d} (hp : p ∈ U) (v : E d) :
    v ∈ MorseBott.hessianKer f p ↔ H p v = 0 := by
  constructor
  · intro hv
    have hz : MorseBott.hessian f p v = 0 := hv
    have : ∀ w : E d, ⟪H p v, w⟫ = 0 := by
      intro w
      rw [← morseBott_hessian_apply hHess hp v w, hz]
      rfl
    have := this (H p v)
    exact inner_self_eq_zero.mp this
  · intro hv
    have : MorseBott.hessian f p v = 0 := by
      ext w
      rw [morseBott_hessian_apply hHess hp v w, hv]
      simp
    exact this

/-! ## The two solution sets -/

/-- A global minimizer realizes the infimal value. -/
theorem fStar_eq_of_mem_argmin {f : E d → ℝ} (hbdd : BddBelow (Set.range f))
    {x : E d} (hx : x ∈ argminSet f) : f x = fStar f :=
  le_antisymm (le_ciInf (fun y => hx y)) (ciInf_le hbdd x)

/-- **The two solution sets coincide.**  Rebjock–Boumal's `S` is the set of
local minimizers at the level `f(p)`.  When `p` is a *global* minimizer that
level is `inf f`, so a local minimizer at that level is a global one: the two
sets are equal, and no localization is needed. -/
theorem localMinSet_eq_argminSet {f : E d → ℝ} (hbdd : BddBelow (Set.range f))
    {p : E d} (hp : p ∈ argminSet f) :
    MorseBott.localMinSet f p = argminSet f := by
  have hfp : f p = fStar f := fStar_eq_of_mem_argmin hbdd hp
  ext x
  constructor
  · rintro ⟨-, hx⟩
    intro y
    rw [hx, hfp]
    exact ciInf_le hbdd y
  · intro hx
    exact ⟨Filter.Eventually.of_forall (fun y => hx y),
      by rw [fStar_eq_of_mem_argmin hbdd hx, hfp]⟩

/-! ## Federer's tangent cone at a point of a `C¹` graph

The graph normalizations `φ(0) = 0` and `Dφ(0) = 0` say exactly that the normal
component of a chord is `o` of its tangential component.  That single estimate
gives both inclusions. -/

/-- The graph map is `o(‖u‖)` at the origin: the quantitative form of
`φ(0) = 0`, `Dφ(0) = 0`. -/
theorem graph_littleO {T : Submodule ℝ (E d)} {φ : T → Tᗮ}
    (hφC1 : ContDiffAt ℝ 1 φ 0) (hφ0 : φ 0 = 0) (hdφ0 : fderiv ℝ φ 0 = 0)
    {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ u : T, ‖(u : E d)‖ < δ → ‖((φ u : Tᗮ) : E d)‖ ≤ c * ‖(u : E d)‖ := by
  have hd : HasFDerivAt φ (0 : T →L[ℝ] Tᗮ) 0 := by
    have h := (hφC1.differentiableAt one_ne_zero).hasFDerivAt
    rwa [hdφ0] at h
  have hlo := hd.isLittleO
  simp only [hφ0, sub_zero, zero_apply] at hlo
  have hev := hlo.def hc
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hbound⟩ := hev
  refine ⟨δ, hδ, fun u hu => ?_⟩
  have hdu : dist u (0 : T) < δ := by
    rw [dist_eq_norm, sub_zero]
    exact hu
  simpa using hbound hdu

set_option maxHeartbeats 4000000 in
-- the `ε`-`δ` chase runs through a dozen `nlinarith` calls; raise the budget
/-- **A secant direction is tangential.**  A chord of a `C¹` graph has normal
part `o` of its length, so every limit of secant directions lies in the base
subspace. -/
theorem mem_of_federerTangentConeAt_of_localSubmanifold
    {p : E d} {T : Submodule ℝ (E d)}
    (h : MorseBott.IsLocalSubmanifoldAt S p T) {v : E d}
    (hv : Federer.FedererTangentConeAt S p v) : v ∈ T := by
  obtain ⟨-, U, hU, φ, hφC1, hφ0, hdφ0, hgraph⟩ := h
  obtain ⟨rU, hrU, hball⟩ := Metric.mem_nhds_iff.mp hU
  rcases eq_or_ne v 0 with rfl | hv0
  · exact T.zero_mem
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  rcases hv with h0 | hcone
  · exact absurd h0 hv0
  -- the normal component of `v` is below every `ε`
  have key : ∀ ε : ℝ, 0 < ε → ‖Tᗮ.starProjection v‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ :=
      graph_littleO hφC1 hφ0 hdφ0 (c := ε / (2 * (‖v‖ + 1))) (by positivity)
    obtain ⟨q, hqS, hqpos, hqlt, hqdir⟩ :=
      hcone (min (ε / 2) (min δ rU)) (lt_min (by linarith) (lt_min hδ hrU))
    set D : ℝ := ‖q - p‖ with hD
    have hDδ : D < δ :=
      lt_of_lt_of_le hqlt (le_trans (min_le_right _ _) (min_le_left _ _))
    have hDr : D < rU :=
      lt_of_lt_of_le hqlt (le_trans (min_le_right _ _) (min_le_right _ _))
    have hqU : q ∈ U := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hDr)
    have hgq := (hgraph q hqU).mp hqS
    have htan : ‖((T.orthogonalProjectionOnto (q - p) : T) : E d)‖ < δ := by
      rw [coe_orthogonalProjectionOnto_apply]
      exact lt_of_le_of_lt (norm_starProjection_apply_le T (q - p)) hDδ
    have hnorm : ‖Tᗮ.starProjection (q - p)‖ ≤ ε / (2 * (‖v‖ + 1)) * D := by
      have h1 : Tᗮ.starProjection (q - p)
          = ((φ (T.orthogonalProjectionOnto (q - p)) : Tᗮ) : E d) := by
        rw [← coe_orthogonalProjectionOnto_apply]; exact hgq
      rw [h1]
      refine le_trans (hbound _ htan) ?_
      have h2 := norm_starProjection_apply_le T (q - p)
      rw [coe_orthogonalProjectionOnto_apply]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hsplit : v = (v - (‖v‖ / D) • (q - p)) + (‖v‖ / D) • (q - p) := by abel
    have hlin : Tᗮ.starProjection v
        = Tᗮ.starProjection (v - (‖v‖ / D) • (q - p))
          + (‖v‖ / D) • Tᗮ.starProjection (q - p) := by
      conv_lhs => rw [hsplit]
      rw [map_add, map_smul]
    rw [hlin]
    refine le_trans (norm_add_le _ _) ?_
    have hA : ‖Tᗮ.starProjection (v - (‖v‖ / D) • (q - p))‖ ≤ ε / 2 :=
      le_trans (norm_starProjection_apply_le _ _)
        (le_of_lt (lt_of_lt_of_le hqdir (min_le_left _ _)))
    have hB : ‖(‖v‖ / D) • Tᗮ.starProjection (q - p)‖ ≤ ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h2 : ‖v‖ / D * ‖Tᗮ.starProjection (q - p)‖
          ≤ ‖v‖ / D * (ε / (2 * (‖v‖ + 1)) * D) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      refine le_trans h2 ?_
      have h3 : ‖v‖ / D * (ε / (2 * (‖v‖ + 1)) * D) = ε * ‖v‖ / (2 * (‖v‖ + 1)) := by
        field_simp
      rw [h3, div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
      nlinarith [hε.le, norm_nonneg v]
    linarith
  have hzero : Tᗮ.starProjection v = 0 := by
    by_contra hne
    have hpos : 0 < ‖Tᗮ.starProjection v‖ := norm_pos_iff.mpr hne
    have hhalf := key (‖Tᗮ.starProjection v‖ / 2) (by linarith)
    linarith
  have hdec := T.starProjection_add_starProjection_orthogonal v
  rw [hzero, add_zero] at hdec
  rw [← hdec]
  exact T.starProjection_apply_mem v

set_option maxHeartbeats 4000000 in
-- the `ε`-`δ` chase runs through a dozen `nlinarith` calls; raise the budget
/-- **A tangential direction is a secant direction.**  The chord from `p` to the
graph point above `t·v` has direction `v + o(1)`. -/
theorem federerTangentConeAt_of_mem_of_localSubmanifold
    {p : E d} {T : Submodule ℝ (E d)}
    (h : MorseBott.IsLocalSubmanifoldAt S p T) {v : E d}
    (hvT : v ∈ T) : Federer.FedererTangentConeAt S p v := by
  obtain ⟨-, U, hU, φ, hφC1, hφ0, hdφ0, hgraph⟩ := h
  obtain ⟨rU, hrU, hball⟩ := Metric.mem_nhds_iff.mp hU
  rcases eq_or_ne v 0 with rfl | hv0
  · exact Or.inl rfl
  right
  intro ε hε
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set c : ℝ := min (1 / 2) (ε / (8 * ‖v‖)) with hc
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c ≤ 1 / 2 := min_le_left _ _
  have hc2 : c ≤ ε / (8 * ‖v‖) := min_le_right _ _
  obtain ⟨δ, hδ, hbound⟩ := graph_littleO hφC1 hφ0 hdφ0 hc0
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ t * ‖v‖ < min δ (min (rU / 2) (ε / 2)) := by
    refine ⟨min 1 (min δ (min (rU / 2) (ε / 2))) / (2 * ‖v‖), by positivity, ?_⟩
    have hm : 0 < min 1 (min δ (min (rU / 2) (ε / 2))) :=
      lt_min one_pos (lt_min hδ (lt_min (by linarith) (by linarith)))
    have h1 : min 1 (min δ (min (rU / 2) (ε / 2))) / (2 * ‖v‖) * ‖v‖
        = min 1 (min δ (min (rU / 2) (ε / 2))) / 2 := by field_simp
    rw [h1]
    have h2 : min 1 (min δ (min (rU / 2) (ε / 2))) ≤ min δ (min (rU / 2) (ε / 2)) :=
      min_le_right _ _
    linarith
  have htv : t * ‖v‖ < δ := lt_of_lt_of_le ht (min_le_left _ _)
  have htr : t * ‖v‖ < rU / 2 :=
    lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _))
  have hte : t * ‖v‖ < ε / 2 :=
    lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _))
  set u : T := ⟨t • v, T.smul_mem t hvT⟩ with hu
  have hun : ‖(u : E d)‖ = t * ‖v‖ := by
    simp [hu, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have hφu : ‖((φ u : Tᗮ) : E d)‖ ≤ c * (t * ‖v‖) := by
    have h := hbound u (by rw [hun]; exact htv)
    rwa [hun] at h
  set w : E d := ((φ u : Tᗮ) : E d) with hw
  set q : E d := p + t • v + w with hq
  have hqp : q - p = t • v + w := by rw [hq]; abel
  have htvnorm : ‖t • v‖ = t * ‖v‖ := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have hproj1 : T.orthogonalProjectionOnto (q - p) = u := by
    rw [hqp, map_add,
      orthogonalProjectionOnto_mem_subspace_eq_self (⟨t • v, T.smul_mem t hvT⟩ : T),
      orthogonalProjectionOnto_apply_of_mem_orthogonal (φ u).2, add_zero]
  have hproj2 : Tᗮ.starProjection (q - p) = w := by
    rw [hqp, map_add]
    have hmem : (t • v) ∈ Tᗮᗮ := by
      rw [T.orthogonal_orthogonal]; exact T.smul_mem t hvT
    have h1 : Tᗮ.starProjection (t • v) = 0 := by
      rw [← coe_orthogonalProjectionOnto_apply,
        orthogonalProjectionOnto_apply_of_mem_orthogonal hmem]
      simp
    rw [h1, (Tᗮ).starProjection_eq_self_iff.mpr (φ u).2, zero_add]
  have htvpos : 0 < t * ‖v‖ := by positivity
  have hqnorm : ‖q - p‖ ≤ t * ‖v‖ + c * (t * ‖v‖) := by
    rw [hqp]
    refine le_trans (norm_add_le _ _) ?_
    rw [htvnorm]
    linarith [hφu]
  have hqlow : t * ‖v‖ - c * (t * ‖v‖) ≤ ‖q - p‖ := by
    have h1 : ‖t • v‖ ≤ ‖q - p‖ + ‖w‖ := by
      have h2 : t • v = (q - p) - w := by rw [hqp]; abel
      rw [h2]; exact norm_sub_le _ _
    rw [htvnorm] at h1
    linarith [hφu]
  have hDpos : 0 < ‖q - p‖ := by nlinarith [hqlow, hc1, htvpos]
  have hqU : q ∈ U := by
    refine hball ?_
    have h1 : ‖q - p‖ < rU := by nlinarith [hqnorm, hc1, htvpos]
    simpa [Metric.mem_ball, dist_eq_norm] using h1
  have hqS : q ∈ S := by
    rw [hgraph q hqU, coe_orthogonalProjectionOnto_apply, hproj2, hproj1]
  refine ⟨q, hqS, hDpos, by nlinarith [hqnorm, hc1, htvpos, hte], ?_⟩
  set D : ℝ := ‖q - p‖ with hDdef
  have hD1 : (1 - c) * (t * ‖v‖) ≤ D := by nlinarith [hqlow]
  have hD2 : D ≤ (1 + c) * (t * ‖v‖) := by nlinarith [hqnorm]
  have hrw : v - (‖v‖ / D) • (q - p)
      = (1 - ‖v‖ * t / D) • v - (‖v‖ / D) • w := by
    rw [hqp, smul_add, smul_smul]
    module
  have hA : ‖(1 - ‖v‖ * t / D) • v‖ ≤ c * ‖v‖ / (1 - c) := by
    have habs : |1 - ‖v‖ * t / D| ≤ c / (1 - c) := by
      rw [mul_comm ‖v‖ t]
      have hrewrite : 1 - t * ‖v‖ / D = (D - t * ‖v‖) / D := by field_simp
      rw [hrewrite, abs_div, abs_of_pos hDpos,
        div_le_div_iff₀ hDpos (by linarith : (0:ℝ) < 1 - c)]
      have hAD : |D - t * ‖v‖| ≤ c * (t * ‖v‖) := by
        rw [abs_le]; constructor <;> linarith
      nlinarith [hAD, hD1, hc0, hc1, htvpos]
    calc ‖(1 - ‖v‖ * t / D) • v‖ = |1 - ‖v‖ * t / D| * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ c / (1 - c) * ‖v‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg v)
      _ = c * ‖v‖ / (1 - c) := by ring
  have hB : ‖(‖v‖ / D) • w‖ ≤ c * ‖v‖ / (1 - c) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖v‖ / D * ‖w‖ ≤ ‖v‖ / D * (c * (t * ‖v‖)) :=
      mul_le_mul_of_nonneg_left hφu (by positivity)
    refine le_trans h1 ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hDpos (by linarith)]
    nlinarith [hD1, hc0, htvpos, norm_nonneg v]
  have hsum : c * ‖v‖ / (1 - c) + c * ‖v‖ / (1 - c) < ε := by
    have hle : c * ‖v‖ / (1 - c) ≤ 2 * (c * ‖v‖) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hc0, hc1, norm_nonneg v]
    have hcv : 4 * (c * ‖v‖) ≤ ε / 2 := by
      have h1 : c * ‖v‖ ≤ ε / (8 * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hc2 (norm_nonneg v)
      have h2 : ε / (8 * ‖v‖) * ‖v‖ = ε / 8 := by field_simp
      rw [h2] at h1
      linarith
    linarith
  rw [hrw]
  calc ‖(1 - ‖v‖ * t / D) • v - (‖v‖ / D) • w‖
      ≤ ‖(1 - ‖v‖ * t / D) • v‖ + ‖(‖v‖ / D) • w‖ := norm_sub_le _ _
    _ ≤ c * ‖v‖ / (1 - c) + c * ‖v‖ / (1 - c) := by linarith
    _ < ε := hsum

/-- **Federer's tangent cone at a point of a `C¹` submanifold is its tangent
space.** -/
theorem federerTangentConeAt_iff_mem_of_localSubmanifold
    {p : E d} {T : Submodule ℝ (E d)}
    (h : MorseBott.IsLocalSubmanifoldAt S p T) (v : E d) :
    Federer.FedererTangentConeAt S p v ↔ v ∈ T :=
  ⟨fun hv => mem_of_federerTangentConeAt_of_localSubmanifold h hv,
    fun hv => federerTangentConeAt_of_mem_of_localSubmanifold h hv⟩

/-! ## (P1)–(P2) of the paper

Rebjock–Boumal's Corollary 2.17, instantiated at a point of `S = argmin f`, and
read in the vocabulary of the basin proof. -/

/-- **The local Morse–Bott property at a global minimizer**, from (A2)–(A4).
This is Corollary 2.17 of Rebjock–Boumal — (P1)–(P2) of the paper — proved in
`Basin/MorseBott/` and applied here. -/
theorem isMuMB_of_pl {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {mu LH : ℝ}
    (hω : 0 < ω)
    (hS : S = argminSet f) (hbdd : BddBelow (Set.range f))
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω, ‖H x - H z‖ ≤ LH * ‖x - z‖)
    (hmu : 0 < mu)
    (hPL : ∀ x ∈ halfTube S ω, 2 * mu * (f x - fStar f) ≤ ‖gradient f x‖ ^ 2)
    {p : E d} (hp : p ∈ S) : MorseBott.IsMuMB f mu p := by
  have hUopen : IsOpen (halfTube S ω) := halfTube_isOpen S ω
  have hpU : p ∈ halfTube S ω := mem_halfTube_of_mem hω hp
  have hpA : p ∈ argminSet f := hS ▸ hp
  -- `H` is continuous on the tube, being Lipschitz there
  have hHcont : ContinuousOn H (halfTube S ω) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := LH.toNNReal) ?_).continuousOn
    intro x hx z hz
    rw [dist_eq_norm, dist_eq_norm]
    refine le_trans (hHlip x hx z hz) ?_
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal LH) (norm_nonneg _)
  have hf : ContDiffAt ℝ 2 f p :=
    contDiffAt_two_of_hessData hUopen hf_diff hHess hHcont hpU
  have hmin : IsLocalMin f p := Filter.Eventually.of_forall (fun y => hpA y)
  have hfp : f p = fStar f := fStar_eq_of_mem_argmin hbdd hpA
  have hPLp : MorseBott.MuPL f mu p := by
    filter_upwards [hUopen.mem_nhds hpU] with x hx
    have h1 := hPL x hx
    have h2 : ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by
      rw [fderiv_eq_toDualCLM]
      exact (InnerProductSpace.toDual ℝ (E d)).norm_map _
    have hpos : (0:ℝ) < 2 * mu := by positivity
    rw [hfp, h2, inv_mul_eq_div, le_div_iff₀ hpos]
    nlinarith [h1]
  exact MorseBott.muPL_implies_muMB f mu p hmu hf hmin hPLp

/-- **(P1): `S` is a `C¹` submanifold near `p`, with tangent space
`ker ∇²f(p)`.**  The Rebjock–Boumal solution set is the set of local minimizers
at the level `f(p)`; at a global minimizer that is `S` itself. -/
theorem localSubmanifold_of_pl {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {mu LH : ℝ}
    (hω : 0 < ω)
    (hS : S = argminSet f) (hbdd : BddBelow (Set.range f))
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω, ‖H x - H z‖ ≤ LH * ‖x - z‖)
    (hmu : 0 < mu)
    (hPL : ∀ x ∈ halfTube S ω, 2 * mu * (f x - fStar f) ≤ ‖gradient f x‖ ^ 2)
    {p : E d} (hp : p ∈ S) :
    MorseBott.IsLocalSubmanifoldAt S p (MorseBott.hessianKer f p) := by
  obtain ⟨-, -, hsub, -⟩ :=
    isMuMB_of_pl (H := H) (LH := LH) hω hS hbdd hf_diff hHess hHlip hmu hPL hp
  rwa [localMinSet_eq_argminSet hbdd (hS ▸ hp), ← hS] at hsub

/-- **(P1), in the form the frame construction consumes it.**
Federer's tangent cone at `p ∈ S` is the linear subspace `ker ∇²f(p)`, so the
orthogonal projector onto it exists. -/
theorem tangent_exists_of_pl {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {mu LH : ℝ}
    (hω : 0 < ω)
    (hS : S = argminSet f) (hbdd : BddBelow (Set.range f))
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω, ‖H x - H z‖ ≤ LH * ‖x - z‖)
    (hmu : 0 < mu)
    (hPL : ∀ x ∈ halfTube S ω, 2 * mu * (f x - fStar f) ≤ ‖gradient f x‖ ^ 2) :
    ∀ p ∈ S, ∃ P : E d →L[ℝ] E d,
      Federer.OrthogonalProjectionOntoFedererTangentCone S p P := by
  intro p hp
  refine ⟨Federer.orthogonalProjectionOperator (MorseBott.hessianKer f p),
    ⟨MorseBott.hessianKer f p, ?_, rfl⟩⟩
  exact federerTangentConeAt_iff_mem_of_localSubmanifold
    (localSubmanifold_of_pl (H := H) (LH := LH) hω hS hbdd hf_diff hHess hHlip hmu hPL hp)

/-- The frame's tangent projector projects onto `ker ∇²f(p)`. -/
theorem tang_eq_hessianKer {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {mu LH : ℝ}
    (G : ReachFrame S τ ω)
    (hspec : ∀ p ∈ S, Federer.OrthogonalProjectionOntoFedererTangentCone S p (G.tang p))
    (hS : S = argminSet f) (hbdd : BddBelow (Set.range f))
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω, ‖H x - H z‖ ≤ LH * ‖x - z‖)
    (hmu : 0 < mu)
    (hPL : ∀ x ∈ halfTube S ω, 2 * mu * (f x - fStar f) ≤ ‖gradient f x‖ ^ 2)
    {p : E d} (hp : p ∈ S) :
    G.tang p = Federer.orthogonalProjectionOperator (MorseBott.hessianKer f p) := by
  have hω : 0 < ω := G.om_pos
  obtain ⟨T, hT, hPT⟩ := hspec p hp
  have hker := federerTangentConeAt_iff_mem_of_localSubmanifold
    (localSubmanifold_of_pl (H := H) (LH := LH) hω hS hbdd hf_diff hHess hHlip hmu hPL hp)
  have hTeq : T = MorseBott.hessianKer f p := by
    ext v
    exact (hT v).symm.trans (hker v)
  rw [hPT, hTeq]

/-- **`T_pS = ker ∇²f(p)`, in operator form.**  No symmetry of the Hessian is
used: the Morse–Bott tangent space *is* the kernel of the Hessian operator. -/
theorem hess_apply_tang_eq_zero {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {mu LH : ℝ}
    (G : ReachFrame S τ ω)
    (hspec : ∀ p ∈ S, Federer.OrthogonalProjectionOntoFedererTangentCone S p (G.tang p))
    (hS : S = argminSet f) (hbdd : BddBelow (Set.range f))
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω, ‖H x - H z‖ ≤ LH * ‖x - z‖)
    (hmu : 0 < mu)
    (hPL : ∀ x ∈ halfTube S ω, 2 * mu * (f x - fStar f) ≤ ‖gradient f x‖ ^ 2) :
    ∀ p ∈ S, ∀ x : E d, H p (G.tang p x) = 0 := by
  intro p hp x
  have hω : 0 < ω := G.om_pos
  rw [tang_eq_hessianKer (H := H) (LH := LH) (mu := mu) G hspec hS hbdd hf_diff hHess
    hHlip hmu hPL hp]
  refine (mem_morseBott_hessianKer_iff (U := halfTube S ω) hHess
    (mem_halfTube_of_mem hω hp) _).mp ?_
  exact Federer.orthogonalProjectionOperator_apply_mem

/-- **(P2), the normal Hessian bound.**
`⟪∇²f(p)u,u⟫ ≥ μ‖u‖²` for every `u ⟂ T_pS`, at every `p ∈ S`. -/
theorem normalhess_of_pl {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {mu LH : ℝ}
    (G : ReachFrame S τ ω)
    (hspec : ∀ p ∈ S, Federer.OrthogonalProjectionOntoFedererTangentCone S p (G.tang p))
    (hS : S = argminSet f) (hbdd : BddBelow (Set.range f))
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω, ‖H x - H z‖ ≤ LH * ‖x - z‖)
    (hmu : 0 < mu)
    (hPL : ∀ x ∈ halfTube S ω, 2 * mu * (f x - fStar f) ≤ ‖gradient f x‖ ^ 2) :
    ∀ p ∈ S, ∀ u : E d, G.tang p u = 0 → mu * ‖u‖ ^ 2 ≤ ⟪H p u, u⟫ := by
  intro p hp u hu
  have hω : 0 < ω := G.om_pos
  obtain ⟨-, -, -, hcoer⟩ :=
    isMuMB_of_pl (H := H) (LH := LH) hω hS hbdd hf_diff hHess hHlip hmu hPL hp
  -- `G.tang p u = 0` says `u ⟂ ker ∇²f(p)`
  have hzero : (MorseBott.hessianKer f p).starProjection u = 0 := by
    rw [tang_eq_hessianKer (H := H) (LH := LH) (mu := mu) G hspec hS hbdd hf_diff hHess
      hHlip hmu hPL hp] at hu
    exact hu
  have hmem : u ∈ (MorseBott.hessianKer f p)ᗮ := by
    have hdec := (MorseBott.hessianKer f p).starProjection_add_starProjection_orthogonal u
    rw [hzero, zero_add] at hdec
    rw [← hdec]
    exact (MorseBott.hessianKer f p)ᗮ.starProjection_apply_mem u
  have h := hcoer u hmem
  rwa [morseBott_hessian_apply hHess (mem_halfTube_of_mem hω hp) u u] at h

end Basin

end
