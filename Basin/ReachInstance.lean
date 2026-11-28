import Basin.Geometry
import Basin.Reach
import Basin.MorseBottBridge
import Basin.TangentVariation

/-!
# constructing a `ReachFrame` from positive reach

`Basin.ReachFrame S τ ω` has twelve fields.  This file builds one from
`HasReachAtLeast S τ` — the *definition* of reach — together with
`Basin.ReachTangentData S τ`, whose single field says that Federer's tangent
cone at each point of `S` is a linear subspace, so that the orthogonal projector
onto it exists.

In the PL setting that field is not an assumption either:
`Basin.reachTangentData_of_pl` discharges it by `Basin.tangent_exists_of_pl`
(`Basin/MorseBottBridge.lean`), which identifies the cone with `ker ∇²f(p)` —
(P1) of the paper.  Everything else is *proved* here from the
definition of reach, using the Federer-4.8 development in `Basin/Reach.lean`.

The frame-rotation estimate (R2) is not a field of `ReachFrame`:
`Basin.norm_tang_sub_le_sharp` (`Basin/TangVarSharp.lean`) proves it from the
reach, with the crude bound of `Basin/TangentVariation.lean` as a qualitative
input, and it is passed to the two lemmas that consume it.
-/

noncomputable section

open scoped Topology NNReal RealInnerProductSpace

namespace Basin

open Federer
  (nearestPointOfReach nearestPointOfReach_spec
    OrthogonalProjectionOntoFedererTangentCone
    orthogonalProjectionOperator
    federer_projection_lipschitz_on_closed_sublevel_from_proximal_normal
    FedererTangentConeAt FedererNormalConeAt IsMetricProjection
    metricProjection_vector_mem_federerNormalCone
    federer_normal_cone_realized_by_projection
    normal_ray_projection_to_exterior_ball
    exterior_ball_to_unit_quadratic_support
    unit_quadratic_support_limit_to_reach
    UnitQuadraticSupportAtRadius)

/-- `Basin.HasReachAtLeast` (the predicate the headline theorem is stated with)
and `Basin.Federer.HasReachAtLeast` (the one the Federer-4.8 development in
`Basin/Reach.lean` is written against) are the *same formula*, declared in two
namespaces; this is the definitional transport between them, and it is the only
bridge needed.  So the reach in Theorem 1 is literally the reach the
geometry consumes. -/
theorem HasReachAtLeast.toProjectionC11 {d : ℕ} {S : Set (E d)} {τ : ℝ}
    (h : HasReachAtLeast S τ) : Federer.HasReachAtLeast S τ :=
  ⟨h.1, h.2⟩

variable {d : ℕ}

/-! ## The geometric data of a set of positive reach

The single field below is **derived**, not assumed, in the PL setting:
`Basin.reachTangentData_of_pl` builds the structure from (A2)–(A4) alone, by
`Basin.tangent_exists_of_pl`.  It is kept as a separate interface because it is
the only tangent data the frame construction needs. -/

/-- The tangent data of a set of positive reach: Federer's tangent cone at each
point is a linear subspace, so the orthogonal projector onto it exists.

The scale `τ` is a phantom index — the field below is purely qualitative and
does not mention it — kept so that the structure reads at the same scale as the
`ReachFrame` it feeds. -/
structure ReachTangentData (S : Set (E d)) (τ : ℝ) : Prop where
  /-- **Federer's tangent cone at `p` is a linear subspace.**  This is the
  `C¹`-submanifold property; in the PL setting it is *derived*
  (`Basin.tangent_exists_of_pl`), not assumed.

  Federer 1959, Thm 4.8(12) identifies `Tan(S,p)` as the dual cone of
  `Nor(S,p)`, which for a general set of positive reach is only a *closed convex
  cone* — a closed half-space has infinite reach and a non-subspace tangent cone.
  What is asked here is strictly more: that `Tan(S,p)` is a **linear
  subspace**, hence carries an orthogonal projector.  In this development it is
  never assumed — `Basin.tangent_exists_of_pl` derives it from (A2)–(A4), which
  is the paper's (P1) (`Tan(S,p) = {w : ⟪∇²f(p)w,w⟫ = 0}`).  The
  paper's (A1) is positive reach and says nothing about submanifolds.

  It is purely qualitative — no constant, no `τ`, no inequality — so it cannot
  smuggle in any of the three reach estimates (R1)–(R3).  It is nevertheless
  load-bearing: the subspace property is what makes both `tang_normal` and
  `chord_normal` go through, since it upgrades `⟪e,v⟫ ≤ 0` to `⟪e,v⟫ = 0`. -/
  tangent_exists : ∀ p ∈ S, ∃ P : E d →L[ℝ] E d,
    OrthogonalProjectionOntoFedererTangentCone S p P

/-! ## Building `ReachTangentData` without the tangent-subspace assumption -/

/-- **`ReachTangentData` from the PL data alone.**  Federer's tangent cone at
`p ∈ S` is the tangent space of the local Morse–Bott manifold, namely
`ker ∇²f(p)` (`Basin.tangent_exists_of_pl`), so the orthogonal projector onto it
exists.  Nothing classical is taken as stated. -/
theorem reachTangentData_of_pl {S : Set (E d)} {τ ω : ℝ}
    {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {mu LH : ℝ}
    (hω : 0 < ω)
    (hS : S = argminSet f) (hbdd : BddBelow (Set.range f))
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω, ‖H x - H z‖ ≤ LH * ‖x - z‖)
    (hmu : 0 < mu)
    (hPL : ∀ x ∈ halfTube S ω, 2 * mu * (f x - fStar f) ≤ ‖gradient f x‖ ^ 2) :
    ReachTangentData S τ where
  tangent_exists :=
    tangent_exists_of_pl hω hS hbdd hf_diff hHess hHlip hmu hPL

/-! ## The tangent projector field -/

open Classical in
/-- The tangent projector field selected by `ReachTangentData.tangent_exists`.
Off `S` (or where no projector exists) it is `0`; every statement below is
restricted to points of `S`. -/
noncomputable def reachTang (S : Set (E d)) (p : E d) : E d →L[ℝ] E d :=
  if h : ∃ P : E d →L[ℝ] E d, OrthogonalProjectionOntoFedererTangentCone S p P then
    h.choose
  else
    0

theorem reachTang_spec {S : Set (E d)} {p : E d}
    (h : ∃ P : E d →L[ℝ] E d, OrthogonalProjectionOntoFedererTangentCone S p P) :
    OrthogonalProjectionOntoFedererTangentCone S p (reachTang S p) := by
  classical
  unfold reachTang
  rw [dite_eq_left h]
  exact h.choose_spec

/-! ## Elementary consequences of being the orthogonal projector onto `Tan(S,p)` -/

section Projector

variable {S : Set (E d)} {p : E d} {P : E d →L[ℝ] E d}

theorem orthogonalProjectionOperator_eq_starProjection (T : Submodule ℝ (E d)) :
    orthogonalProjectionOperator T = T.starProjection := rfl

/-- The tangent projector is self-adjoint. -/
theorem tangProj_selfadj
    (hP : OrthogonalProjectionOntoFedererTangentCone S p P) (u v : E d) :
    @inner ℝ _ _ (P u) v = @inner ℝ _ _ u (P v) := by
  obtain ⟨T, -, rfl⟩ := hP
  rw [orthogonalProjectionOperator_eq_starProjection]
  exact Submodule.inner_starProjection_left_eq_right T u v

/-- A vector of Federer's normal cone is annihilated by the tangent projector.
This uses that `Tan(S,p)` is a *subspace*: `v` and `-v` are both tangent, so the
normal-cone inequality `⟪e, v⟫ ≤ 0` is forced to be an equality. -/
theorem tangProj_apply_eq_zero_of_normal
    (hP : OrthogonalProjectionOntoFedererTangentCone S p P)
    {e : E d} (he : e ∈ FedererNormalConeAt S p) : P e = 0 := by
  obtain ⟨T, hT, rfl⟩ := hP
  have hmem : e ∈ Tᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have h1 : ⟪e, v⟫ ≤ 0 := he v ((hT v).2 hv)
    have h2 : ⟪e, -v⟫ ≤ 0 := he (-v) ((hT (-v)).2 (Submodule.neg_mem _ hv))
    rw [inner_neg_right] at h2
    have hzero : ⟪e, v⟫ = 0 := le_antisymm h1 (by linarith)
    rw [real_inner_comm]
    exact hzero
  rw [orthogonalProjectionOperator_eq_starProjection]
  exact (Submodule.starProjection_apply_eq_zero_iff T).2 hmem

/-- The normal residual `v - P v` lies in the orthogonal complement of the
tangent space. -/
theorem sub_starProjection_mem_orthogonal' (T : Submodule ℝ (E d)) (v : E d) :
    v - orthogonalProjectionOperator T v ∈ Tᗮ := by
  rw [orthogonalProjectionOperator_eq_starProjection]
  exact Submodule.sub_starProjection_mem_orthogonal v

/-- `⟪v - P v, v⟫ = ‖v - P v‖²` for an orthogonal projector `P`. -/
theorem inner_residual_self (T : Submodule ℝ (E d)) (v : E d) :
    ⟪v - orthogonalProjectionOperator T v, v⟫ =
      ‖v - orthogonalProjectionOperator T v‖ ^ 2 := by
  have hres : v - orthogonalProjectionOperator T v ∈ Tᗮ :=
    sub_starProjection_mem_orthogonal' T v
  have hPmem : orthogonalProjectionOperator T v ∈ T := by
    rw [orthogonalProjectionOperator_eq_starProjection]
    exact Submodule.starProjection_apply_mem T v
  have horth : ⟪v - orthogonalProjectionOperator T v,
      orthogonalProjectionOperator T v⟫ = 0 := by
    have h := (Submodule.mem_orthogonal T _).1 hres _ hPmem
    rw [real_inner_comm]
    exact h
  have hsplit : v = (v - orthogonalProjectionOperator T v)
      + orthogonalProjectionOperator T v := by abel
  calc ⟪v - orthogonalProjectionOperator T v, v⟫
      = ⟪v - orthogonalProjectionOperator T v,
          (v - orthogonalProjectionOperator T v)
            + orthogonalProjectionOperator T v⟫ := by rw [← hsplit]
    _ = ⟪v - orthogonalProjectionOperator T v, v - orthogonalProjectionOperator T v⟫
          + ⟪v - orthogonalProjectionOperator T v,
              orthogonalProjectionOperator T v⟫ := by rw [inner_add_right]
    _ = ‖v - orthogonalProjectionOperator T v‖ ^ 2 := by
          rw [horth, real_inner_self_eq_norm_sq, add_zero]

end Projector

/-! ## The proximal-normal / chord estimate, proved from reach -/

/-- **Federer's proximal-normal inequality in tangential form, proved here from
`HasReachAtLeast`.**

For `p, q ∈ S`, the component of the chord `q - p` orthogonal to the tangent
space at `p` is at most `‖q - p‖² / (2τ)`.

Proof sketch.  The residual direction `ν` is a unit vector of `Tan(S,p)ᗮ`, hence
lies in Federer's normal cone at `p`.  Federer 4.8(12) — proved from reach in
`Federer.FedererProximalNormal` — realizes `ν` as an honest
metric-projection direction at every radius `< τ`, which gives the exterior-ball
condition and hence the quadratic support inequality
`⟪ν, q - p⟫ ≤ ‖q - p‖² / (2τ)`.  Finally `⟪ν, q - p⟫` is exactly the residual
norm, because the tangential part of the chord is orthogonal to `ν`. -/
theorem norm_chord_sub_tang_le {S : Set (E d)} {τ : ℝ}
    (hreach : HasReachAtLeast S τ) {p : E d} (hp : p ∈ S)
    {P : E d →L[ℝ] E d} (hP : OrthogonalProjectionOntoFedererTangentCone S p P)
    {q : E d} (hq : q ∈ S) :
    ‖(q - p) - P (q - p)‖ ≤ ‖q - p‖ ^ 2 / (2 * τ) := by
  have hτ : 0 < τ := hreach.1
  have hreach' : Federer.HasReachAtLeast S τ := hreach.toProjectionC11
  obtain ⟨T, hT, rfl⟩ := hP
  set w : E d := (q - p) - orthogonalProjectionOperator T (q - p) with hwdef
  by_cases hw : w = 0
  · rw [hw, norm_zero]
    positivity
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
    set ν : E d := (‖w‖)⁻¹ • w with hνdef
    have hν_norm : ‖ν‖ = 1 := by
      rw [hνdef, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hwpos),
        inv_mul_cancel₀ hwpos.ne']
    -- `ν` is a Federer normal at `p`
    have hwT : w ∈ Tᗮ := by
      rw [hwdef]
      exact sub_starProjection_mem_orthogonal' T (q - p)
    have hνT : ν ∈ Tᗮ := by
      rw [hνdef]
      exact Submodule.smul_mem _ _ hwT
    have hν_normal : ν ∈ FedererNormalConeAt S p := by
      intro z hz
      have hzT : z ∈ T := (hT z).1 hz
      have hzero : ⟪ν, z⟫ = 0 := by
        have h := (Submodule.mem_orthogonal T ν).1 hνT z hzT
        rw [real_inner_comm]
        exact h
      exact le_of_eq hzero
    -- Federer 4.8(12): the normal ray projects back to `p` at every radius `< τ`
    have hsupp : ∀ {ρ : ℝ}, 0 < ρ → ρ < τ → UnitQuadraticSupportAtRadius S p ν ρ := by
      intro ρ hρ hρτ
      exact exterior_ball_to_unit_quadratic_support hρ hν_norm
        (normal_ray_projection_to_exterior_ball hν_norm hρ.le
          (federer_normal_cone_realized_by_projection
            hreach'.isClosed (hreach'.hasLocalReachAtLeast hp)
            hν_normal hν_norm hρ hρτ))
    have hfinal : ⟪ν, q - p⟫ ≤ ‖q - p‖ ^ 2 / (2 * τ) :=
      unit_quadratic_support_limit_to_reach hτ hsupp q hq
    -- `⟪ν, q - p⟫ = ‖w‖`
    have hinner : ⟪ν, q - p⟫ = ‖w‖ := by
      rw [hνdef, real_inner_smul_left, hwdef, inner_residual_self T (q - p), ← hwdef]
      field_simp
    rw [hinner] at hfinal
    exact hfinal

/-! ## The construction -/

/-- **The geometric frame of a set of positive reach.**

`proj` is the canonical nearest-point selector, `tang` the orthogonal projector
onto Federer's tangent cone.  All twelve fields are discharged; only the *existence*
of the tangent projector and the tangent-variation constant come from
`ReachTangentData`, everything else is proved from `HasReachAtLeast`. -/
noncomputable def reachFrame {S : Set (E d)} {τ ω : ℝ}
    (hreach : HasReachAtLeast S τ) (hdata : ReachTangentData S τ)
    (hω : 0 < ω) (hωτ : ω ≤ τ) :
    Basin.ReachFrame S τ ω := by
  classical
  have hτ : 0 < τ := hreach.1
  have hreach' : Federer.HasReachAtLeast S τ := hreach.toProjectionC11
  have htube : ∀ x ∈ halfTube S ω, Metric.infDist x S < ω / 2 := fun _ hx => hx
  have htube' : ∀ x ∈ halfTube S ω, Metric.infDist x S < τ := by
    intro x hx
    exact lt_trans (htube x hx) (by linarith)
  have hspec : ∀ p ∈ S, OrthogonalProjectionOntoFedererTangentCone S p (reachTang S p) :=
    fun p hp => reachTang_spec (hdata.tangent_exists p hp)
  refine
    { proj := nearestPointOfReach hreach'
      tang := reachTang S
      tau_pos := hτ
      om_pos := hω
      om_le := hωτ
      proj_mem := ?_
      tang_normal := ?_
      chord_normal := ?_
      proj_lip_on := ?_
      tang_selfadj := ?_
      tang_idem := ?_
      proj_dist := ?_ }
  · -- `proj` lands in `S`
    intro x hx
    exact (nearestPointOfReach_spec hreach' (htube' x hx)).1
  · -- `tang (proj x) (x - proj x) = 0`
    intro x hx
    have hspecx := nearestPointOfReach_spec hreach' (htube' x hx)
    have hmp : IsMetricProjection S
        (nearestPointOfReach hreach' x + (x - nearestPointOfReach hreach' x))
        (nearestPointOfReach hreach' x) := by
      refine ⟨hspecx.1, ?_⟩
      rw [show nearestPointOfReach hreach' x + (x - nearestPointOfReach hreach' x) = x by abel]
      exact hspecx.2
    exact tangProj_apply_eq_zero_of_normal (hspec _ hspecx.1)
      (metricProjection_vector_mem_federerNormalCone hmp)
  · -- (R1) chord/proximal-normal inequality
    intro p hp q hq
    exact norm_chord_sub_tang_le hreach hp (hspec p hp) hq
  · -- (R3) Federer's projection estimate, at every radius `r ≤ τ/2`
    intro r hr0 hrhalf x hx y hy
    have hrlt : r < τ := by linarith
    have h := federer_projection_lipschitz_on_closed_sublevel_from_proximal_normal
      (S := S) (τ := τ) (r := r) hr0 hrlt hreach' x hx y hy
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h
  · -- self-adjointness
    intro p hp u v
    exact tangProj_selfadj (hspec p hp) u v
  · -- idempotence
    intro p hp u
    exact (hspec p hp).idem_apply
  · -- `proj` realizes the distance
    intro x hx
    rw [← dist_eq_norm]
    exact (nearestPointOfReach_spec hreach' (htube' x hx)).2

/-- The frame's tangent projector field is `reachTang`, by construction. -/
theorem reachFrame_tang {S : Set (E d)} {τ ω : ℝ}
    (hreach : HasReachAtLeast S τ) (hdata : ReachTangentData S τ)
    (hω : 0 < ω) (hωτ : ω ≤ τ) :
    (reachFrame (ω := ω) hreach hdata hω hωτ).tang = reachTang S := rfl

end Basin

end
