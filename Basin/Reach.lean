import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Path
import Mathlib.Topology.Separation.Connected

/-!
# Federer reach geometry

The positive-reach geometry the development runs on: Federer's tangent and
normal cones, the nearest-point projection on a reach tube, the proximal-normal
inequality and the projection Lipschitz estimate.  The tangent-space variation
bound (R2) is not here: `Basin.norm_tang_sub_le_sharp` in
`Basin/TangVarSharp.lean` proves it from the reach; the crude bound of
`Basin/TangentVariation.lean` enters only qualitatively.

This file imports Mathlib only.
-/

set_option linter.style.setOption false
set_option linter.style.maxHeartbeats false
set_option maxHeartbeats 1000000

namespace Basin

/-! ### -/

noncomputable section

open scoped Topology NNReal

namespace Federer

variable {d : ℕ}

/-- The ambient Euclidean space `R^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A set has reach at least `τ` if every point closer than `τ` has a unique
nearest point in the set. -/
def HasReachAtLeast (S : Set (E d)) (τ : ℝ) : Prop :=
  0 < τ ∧
    ∀ x : E d, Metric.infDist x S < τ →
      ∃! p : E d, p ∈ S ∧ dist x p = Metric.infDist x S

/-- Canonical nearest-point selector associated with a reach proof.  Outside the
reach tube this returns `0`; the theorem below only asserts regularity on
smaller tubes, where this selector agrees with the unique nearest point. -/
noncomputable def nearestPointOfReach
    {d : ℕ} {S : Set (E d)} {τ : ℝ}
    (hreach : HasReachAtLeast S τ) (x : E d) : E d :=
  if hx : Metric.infDist x S < τ then
    Classical.choose (hreach.2 x hx)
  else
    0

/-- Inside the reach tube, the canonical selector is the unique nearest point. -/
theorem nearestPointOfReach_spec
    {d : ℕ} {S : Set (E d)} {τ : ℝ}
    (hreach : HasReachAtLeast S τ) {x : E d}
    (hx : Metric.infDist x S < τ) :
    nearestPointOfReach hreach x ∈ S ∧
      dist x (nearestPointOfReach hreach x) = Metric.infDist x S := by
  dsimp [nearestPointOfReach]
  rw [dite_eq_left hx]
  exact (Classical.choose_spec (hreach.2 x hx)).1

end Federer

end

/-! ### -/

noncomputable section

open scoped Topology NNReal

namespace Federer

/-- Positive reach forces the underlying set to be closed. -/
theorem HasReachAtLeast.isClosed
    {d : ℕ} {S : Set (E d)} {τ : ℝ}
    (hreach : HasReachAtLeast S τ) : IsClosed S := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hxτ : Metric.infDist x S < τ := by
    rw [Metric.infDist_zero_of_mem_closure hx]
    exact hreach.1
  rcases nearestPointOfReach_spec hreach hxτ with ⟨hpS, hpdist⟩
  have hdist0 : dist x (nearestPointOfReach hreach x) = 0 := by
    simpa [Metric.infDist_zero_of_mem_closure hx] using hpdist
  have hx_eq : x = nearestPointOfReach hreach x := dist_eq_zero.mp hdist0
  rw [hx_eq]
  exact hpS

/-- The canonical selector lands in `S` inside the reach tube. -/
theorem nearestPointOfReach_mem
    {d : ℕ} {S : Set (E d)} {τ : ℝ}
    (hreach : HasReachAtLeast S τ) {x : E d}
    (hx : Metric.infDist x S < τ) :
    nearestPointOfReach hreach x ∈ S :=
  (nearestPointOfReach_spec hreach hx).1

/-- The canonical selector realizes the metric distance inside the reach tube,
in the norm convention used by the projection regularity package. -/
theorem nearestPointOfReach_norm_eq_infDist
    {d : ℕ} {S : Set (E d)} {τ : ℝ}
    (hreach : HasReachAtLeast S τ) {x : E d}
    (hx : Metric.infDist x S < τ) :
    ‖x - nearestPointOfReach hreach x‖ = Metric.infDist x S := by
  simpa [dist_eq_norm] using (nearestPointOfReach_spec hreach hx).2

/-- The nearest point in a reach tube is unique. -/
theorem HasReachAtLeast.unique_nearest
    {d : ℕ} {S : Set (E d)} {τ : ℝ} (hreach : HasReachAtLeast S τ)
    {x p q : E d}
    (hx : Metric.infDist x S < τ)
    (hp : p ∈ S ∧ dist x p = Metric.infDist x S)
    (hq : q ∈ S ∧ dist x q = Metric.infDist x S) : p = q := by
  rcases hreach with ⟨_, huniq⟩
  rcases huniq x hx with ⟨_p0, _hp0, huniq0⟩
  exact (huniq0 p ⟨hp.1, hp.2⟩).trans (huniq0 q ⟨hq.1, hq.2⟩).symm

end Federer

end

/-! ### -/

noncomputable section

open scoped Topology NNReal RealInnerProductSpace

namespace Federer

/-- The standard proximal-normal inequality for a set with reach at least `τ`.

For `p = nearestPointOfReach hreach x` and every `q ∈ S`, the normal vector
`x - p` has quadratic support error bounded by curvature radius `τ`. -/
def ReachProximalNormalInequality
    {d : ℕ} (S : Set (E d)) (τ : ℝ)
    (hreach : HasReachAtLeast S τ) : Prop :=
  ∀ {x : E d}, Metric.infDist x S < τ →
    ∀ {q : E d}, q ∈ S →
      (⟪x - nearestPointOfReach hreach x,
        q - nearestPointOfReach hreach x⟫) ≤
        (‖x - nearestPointOfReach hreach x‖ / (2 * τ)) *
          ‖q - nearestPointOfReach hreach x‖ ^ 2

end Federer

end

/-! ### -/

noncomputable section

open scoped Topology NNReal RealInnerProductSpace BoundedContinuousFunction

open MeasureTheory

namespace Federer

/-- The deterministic sequence of positive radii used in the contradiction
part of Federer 4.8(11). -/
private def federerContradictionScale (ε : ℝ) (n : ℕ) : ℝ :=
  (ε / 2) * (((n : ℝ) + 1)⁻¹)

private lemma federerContradictionScale_pos
    {ε : ℝ} (hε_pos : 0 < ε) (n : ℕ) :
    0 < federerContradictionScale ε n := by
  dsimp [federerContradictionScale]
  positivity

private lemma federerContradictionScale_lt
    {ε : ℝ} (hε_pos : 0 < ε) (n : ℕ) :
    federerContradictionScale ε n < ε := by
  have hden_pos : 0 < (n : ℝ) + 1 := by positivity
  have hfrac_le_one : (((n : ℝ) + 1)⁻¹) ≤ 1 := by
    have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [inv_le_one₀ hden_pos]
    nlinarith
  have hscale_le_half :
      federerContradictionScale ε n ≤ ε / 2 := by
    dsimp [federerContradictionScale]
    exact mul_le_of_le_one_right (by positivity) hfrac_le_one
  nlinarith

private lemma federerContradictionScale_tendsto_zero
    (ε : ℝ) :
  Filter.Tendsto (federerContradictionScale ε) Filter.atTop (𝓝 0) := by
  simpa using!
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ε / 2)

/-- `p` is a metric projection of `z` onto `S`. -/
def IsMetricProjection
    {d : ℕ} (S : Set (E d)) (z p : E d) : Prop :=
  p ∈ S ∧ dist z p = Metric.infDist z S

/-- `p` is the unique metric projection of `z` onto `S`. -/
def IsUniqueMetricProjection
    {d : ℕ} (S : Set (E d)) (z p : E d) : Prop :=
  IsMetricProjection S z p ∧
    ∀ q : E d, IsMetricProjection S z q → q = p

/-- Federer's `Unp(S)`: the points with a unique metric projection onto `S`. -/
def UniqueProjectionDomain
    {d : ℕ} (S : Set (E d)) : Set (E d) :=
  {x | ∃! q : E d, q ∈ S ∧ dist x q = Metric.infDist x S}

/-- The nearest-point selector on Federer's unique-projection domain `Unp(S)`.
Outside `Unp(S)` this arbitrary totalization returns `0`; all theorem
statements below restrict to `UniqueProjectionDomain S`. -/
noncomputable def uniqueProjectionPoint
    {d : ℕ} (S : Set (E d)) (x : E d) : E d :=
  by
    classical
    exact if hx : x ∈ UniqueProjectionDomain S then Classical.choose hx else 0

/-- The normal ray based at `p` in direction `u` projects to `p` at radius
`ρ`. -/
def NormalRayProjectsTo
    {d : ℕ} (S : Set (E d)) (p u : E d) (ρ : ℝ) : Prop :=
  IsUniqueMetricProjection S (p + ρ • u) p

/-- A unit proximal normal direction at `p`: for some positive radius along the
ray, `p` is the unique nearest point. -/
def UnitProximalNormalAt
    {d : ℕ} (S : Set (E d)) (p u : E d) : Prop :=
  p ∈ S ∧ ‖u‖ = 1 ∧
    ∃ ρ : ℝ, 0 < ρ ∧ NormalRayProjectsTo S p u ρ

/-- The exterior ball condition along a unit normal ray: the open ball centered
at `p + ρ u` with radius `ρ` misses `S`. -/
def ExteriorBallOnNormalRay
    {d : ℕ} (S : Set (E d)) (p u : E d) (ρ : ℝ) : Prop :=
  ∀ q : E d, q ∈ S → ρ ≤ dist (p + ρ • u) q

/-- Unit-normal quadratic support at a fixed radius. -/
def UnitQuadraticSupportAtRadius
    {d : ℕ} (S : Set (E d)) (p u : E d) (ρ : ℝ) : Prop :=
  ∀ q : E d, q ∈ S →
    ⟪u, q - p⟫ ≤ ‖q - p‖ ^ 2 / (2 * ρ)

/-- Quadratic support for the actual projection vector `x - p`. -/
def ProjectionVectorQuadraticSupport
    {d : ℕ} (S : Set (E d)) (τ : ℝ) (x p : E d) : Prop :=
  ∀ q : E d, q ∈ S →
    ⟪x - p, q - p⟫ ≤
      (‖x - p‖ / (2 * τ)) * ‖q - p‖ ^ 2

/-- Bouligand/Federer tangent cone at a point of a set, in a sequence-free
epsilon formulation.

For nonzero `w`, this says that points of `S` approach `p` with secant
directions approaching the direction of `w`.  The cone scale is carried by
`‖w‖`. -/
def FedererTangentConeAt
    {d : ℕ} (S : Set (E d)) (p : E d) (w : E d) : Prop :=
  w = 0 ∨
    ∀ ε : ℝ, 0 < ε →
      ∃ q : E d, q ∈ S ∧
        0 < ‖q - p‖ ∧ ‖q - p‖ < ε ∧
        ‖w - (‖w‖ / ‖q - p‖) • (q - p)‖ < ε

/-- Distance-quotient formulation of tangency from Federer 4.8(10):
`dist(p + t w, S) / t` has arbitrarily small values as `t ↓ 0`. -/
def DistanceQuotientZeroAt
    {d : ℕ} (S : Set (E d)) (p : E d) (w : E d) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ t : ℝ, 0 < t ∧ t < ε ∧
      Metric.infDist (p + t • w) S < ε * t

/-- Federer normal cone, as the polar cone of the tangent cone. -/
def FedererNormalConeAt
    {d : ℕ} (S : Set (E d)) (p : E d) : Set (E d) :=
  {v | ∀ w : E d, FedererTangentConeAt S p w → ⟪v, w⟫ ≤ 0}

/-- Inner-product polar cone with the sign convention used by Federer normals. -/
def PolarCone
    {d : ℕ} (C : Set (E d)) : Set (E d) :=
  {v | ∀ w : E d, w ∈ C → ⟪v, w⟫ ≤ 0}

/-- Closed convex cone predicate for the small local bipolar interface used
below. -/
def IsClosedConvexCone
    {d : ℕ} (C : Set (E d)) : Prop :=
  IsClosed C ∧ (0 : E d) ∈ C ∧
    (∀ a : ℝ, 0 ≤ a → ∀ x : E d, x ∈ C → a • x ∈ C) ∧
      ∀ x : E d, x ∈ C → ∀ y : E d, y ∈ C → x + y ∈ C

/-- Local reach lower bound at a base point, in the form Federer uses: every
point in the open ball of radius `τ` around `p` has a unique nearest point in
`S`. -/
def HasLocalReachAtLeast
    {d : ℕ} (S : Set (E d)) (p : E d) (τ : ℝ) : Prop :=
  p ∈ S ∧
    0 < τ ∧
      ∀ z : E d, dist z p < τ →
        ∃! q : E d, q ∈ S ∧ dist z q = Metric.infDist z S

/-- Vectors of fixed length `r` based at `p` whose endpoints project back to
`p`. -/
def ProjectedNormalVectorAtRadius
    {d : ℕ} (S : Set (E d)) (p : E d) (r : ℝ) (v : E d) : Prop :=
  ‖v‖ = r ∧ IsMetricProjection S (p + v) p

/-- The nonnegative cone generated by projected radius-`r` normal vectors.  This
is the right-hand side of Federer's Theorem 4.8(12).  The zero vector is
included explicitly, since at interior points the normal cone may be `{0}` while
there are no nonzero projected radius vectors. -/
def ProjectedNormalConeAtRadius
    {d : ℕ} (S : Set (E d)) (p : E d) (r : ℝ) : Set (E d) :=
  {w | w = 0 ∨ ∃ a : ℝ, ∃ v : E d,
    0 < a ∧ ProjectedNormalVectorAtRadius S p r v ∧ w = a • v}

/-- The radius-`r` slice of projected normal vectors. -/
def RadiusProjectionVectorSet
    {d : ℕ} (S : Set (E d)) (p : E d) (r : ℝ) : Set (E d) :=
  {v | ProjectedNormalVectorAtRadius S p r v}

/-- The global reach hypothesis gives Federer's local reach hypothesis at each
point of the set. -/
theorem HasReachAtLeast.hasLocalReachAtLeast
    {d : ℕ} {S : Set (E d)} {τ : ℝ}
    (hreach : HasReachAtLeast S τ) {p : E d} (hpS : p ∈ S) :
    HasLocalReachAtLeast S p τ := by
  refine ⟨hpS, hreach.1, ?_⟩
  intro z hz
  exact hreach.2 z
    (lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hpS) hz)

/-- The local reach ball is contained in Federer's unique-projection domain
`Unp(S)`. -/
theorem HasLocalReachAtLeast.ball_subset_uniqueProjectionDomain
    {d : ℕ} {S : Set (E d)} {τ : ℝ} {p : E d}
    (hlocal : HasLocalReachAtLeast S p τ) :
    Metric.ball p τ ⊆ UniqueProjectionDomain S := by
  intro z hz
  exact hlocal.2.2 z (by simpa [Metric.mem_ball] using hz)

/-- Since the local reach ball is open and lies in `Unp(S)`, it lies in the
interior of `Unp(S)`. -/
theorem HasLocalReachAtLeast.ball_subset_interior_uniqueProjectionDomain
    {d : ℕ} {S : Set (E d)} {τ : ℝ} {p : E d}
    (hlocal : HasLocalReachAtLeast S p τ) :
    Metric.ball p τ ⊆ interior (UniqueProjectionDomain S) := by
  exact interior_maximal hlocal.ball_subset_uniqueProjectionDomain Metric.isOpen_ball

/-- On `Unp(S)`, `uniqueProjectionPoint` is a metric projection. -/
theorem uniqueProjectionPoint_spec
    {d : ℕ} {S : Set (E d)} {x : E d}
    (hx : x ∈ UniqueProjectionDomain S) :
    IsMetricProjection S x (uniqueProjectionPoint S x) := by
  dsimp [uniqueProjectionPoint]
  rw [dite_eq_left hx]
  exact (Classical.choose_spec hx).1

/-- On `Unp(S)`, the selected projection lies in `S`. -/
theorem uniqueProjectionPoint_mem
    {d : ℕ} {S : Set (E d)} {x : E d}
    (hx : x ∈ UniqueProjectionDomain S) :
    uniqueProjectionPoint S x ∈ S :=
  (uniqueProjectionPoint_spec hx).1

/-- On `Unp(S)`, the selected projection realizes `infDist`. -/
theorem uniqueProjectionPoint_dist_eq_infDist
    {d : ℕ} {S : Set (E d)} {x : E d}
    (hx : x ∈ UniqueProjectionDomain S) :
    dist x (uniqueProjectionPoint S x) = Metric.infDist x S :=
  (uniqueProjectionPoint_spec hx).2

/-- Norm form of the distance-realization property on `Unp(S)`. -/
theorem uniqueProjectionPoint_norm_eq_infDist
    {d : ℕ} {S : Set (E d)} {x : E d}
    (hx : x ∈ UniqueProjectionDomain S) :
    ‖x - uniqueProjectionPoint S x‖ = Metric.infDist x S := by
  simpa [dist_eq_norm] using uniqueProjectionPoint_dist_eq_infDist hx

/-- On `Unp(S)`, `uniqueProjectionPoint` is the unique metric projection. -/
theorem uniqueProjectionPoint_unique
    {d : ℕ} {S : Set (E d)} {x : E d}
    (hx : x ∈ UniqueProjectionDomain S) :
    IsUniqueMetricProjection S x (uniqueProjectionPoint S x) := by
  refine ⟨uniqueProjectionPoint_spec hx, ?_⟩
  intro q hq
  dsimp [uniqueProjectionPoint]
  rw [dite_eq_left hx]
  exact (Classical.choose_spec hx).2 q hq

/-- Any metric projection on `Unp(S)` agrees with `uniqueProjectionPoint`. -/
theorem uniqueProjectionPoint_eq_of_metricProjection
    {d : ℕ} {S : Set (E d)} {x p : E d}
    (hx : x ∈ UniqueProjectionDomain S)
    (hproj : IsMetricProjection S x p) :
    uniqueProjectionPoint S x = p := by
  exact ((uniqueProjectionPoint_unique hx).2 p hproj).symm

private abbrev farProjectionCandidates
    {d : ℕ} (S : Set (E d)) (p : E d) (R ε : ℝ) : Set (E d) :=
  (S ∩ Metric.closedBall p R) ∩ {q : E d | ε ≤ dist q p}

/-- The compact set used in Federer 4.8(4): closed points of `S` inside a
bounded ball and at least `ε` away from the base projection. -/
lemma farProjectionCandidates_isCompact
    {d : ℕ} {S : Set (E d)} (hclosed : IsClosed S)
    (p : E d) (R ε : ℝ) :
    IsCompact (farProjectionCandidates S p R ε) := by
  have hsep : IsClosed {q : E d | ε ≤ dist q p} :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  simpa [farProjectionCandidates, Set.inter_assoc] using
    ((isCompact_closedBall p R).inter_left hclosed).inter_right hsep

/-- A point of the far compactum is a member of `S`. -/
lemma mem_of_mem_farProjectionCandidates
    {d : ℕ} {S : Set (E d)} {p q : E d} {R ε : ℝ}
    (hq : q ∈ farProjectionCandidates S p R ε) :
    q ∈ S := by
  exact hq.1.1

/-- A point of the far compactum is at least `ε` away from the base point. -/
lemma epsilon_le_of_mem_farProjectionCandidates
    {d : ℕ} {S : Set (E d)} {p q : E d} {R ε : ℝ}
    (hq : q ∈ farProjectionCandidates S p R ε) :
    ε ≤ dist q p := by
  exact hq.2

/-- Pure metric estimate: selected projections at two unique-projection points
are controlled by the base distance and the base projection distance. -/
lemma uniqueProjectionPoint_dist_le
    {d : ℕ} {S : Set (E d)} {x y : E d}
    (hx : x ∈ UniqueProjectionDomain S)
    (hy : y ∈ UniqueProjectionDomain S) :
    dist (uniqueProjectionPoint S y) (uniqueProjectionPoint S x) ≤
      2 * dist y x + 2 * Metric.infDist x S := by
  let p := uniqueProjectionPoint S x
  let q := uniqueProjectionPoint S y
  have hpS : p ∈ S := by
    simpa [p] using uniqueProjectionPoint_mem (S := S) hx
  have hq_y : dist q y = Metric.infDist y S := by
    simpa [q, dist_comm] using uniqueProjectionPoint_dist_eq_infDist (S := S) hy
  have hxp : dist x p = Metric.infDist x S := by
    simpa [p] using uniqueProjectionPoint_dist_eq_infDist (S := S) hx
  have htri_qyp : dist q p ≤ dist q y + dist y p := dist_triangle q y p
  have hinf_y_le : Metric.infDist y S ≤ dist y p :=
    Metric.infDist_le_dist_of_mem hpS
  have hyp_le : dist y p ≤ dist y x + dist x p := dist_triangle y x p
  calc
    dist (uniqueProjectionPoint S y) (uniqueProjectionPoint S x) = dist q p := rfl
    _ ≤ dist q y + dist y p := htri_qyp
    _ = Metric.infDist y S + dist y p := by rw [hq_y]
    _ ≤ dist y p + dist y p := by
      nlinarith
    _ ≤ (dist y x + dist x p) + (dist y x + dist x p) := by
      exact add_le_add hyp_le hyp_le
    _ = 2 * dist y x + 2 * Metric.infDist x S := by
      rw [hxp]
      ring

/-- Nearby selected projections stay in a fixed closed ball around the base
projection. -/
lemma uniqueProjectionPoint_mem_closedBall_near
    {d : ℕ} {S : Set (E d)} {x y : E d}
    (hx : x ∈ UniqueProjectionDomain S)
    (hy : y ∈ UniqueProjectionDomain S)
    (hyx : dist y x < 1) :
    uniqueProjectionPoint S y ∈
      Metric.closedBall (uniqueProjectionPoint S x) (2 * Metric.infDist x S + 2) := by
  have hle := uniqueProjectionPoint_dist_le (S := S) hx hy
  have hlt :
      dist (uniqueProjectionPoint S y) (uniqueProjectionPoint S x) <
        2 * Metric.infDist x S + 2 := by
    nlinarith [hle]
  exact le_of_lt hlt

/-- On the compact set of candidates away from the unique minimizer, the
distance to `x` is separated from the minimum distance by a positive gap. -/
lemma exists_gap_on_farProjectionCandidates
    {d : ℕ} {S : Set (E d)} (hclosed : IsClosed S)
    {x : E d} (hx : x ∈ UniqueProjectionDomain S)
    {R ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ q : E d, q ∈ farProjectionCandidates S (uniqueProjectionPoint S x) R ε →
        Metric.infDist x S + η ≤ dist x q := by
  let p := uniqueProjectionPoint S x
  let K : Set (E d) := farProjectionCandidates S p R ε
  have hKcompact : IsCompact K := by
    simpa [K, p] using farProjectionCandidates_isCompact hclosed p R ε
  by_cases hKne : K.Nonempty
  · have hdist_cont : ContinuousOn (fun q : E d => dist x q) K :=
      (continuous_const.dist continuous_id).continuousOn
    rcases hKcompact.exists_isMinOn hKne hdist_cont with
      ⟨q₀, hq₀K, hq₀min⟩
    have hq₀S : q₀ ∈ S := mem_of_mem_farProjectionCandidates hq₀K
    have hq₀far : ε ≤ dist q₀ p := epsilon_le_of_mem_farProjectionCandidates hq₀K
    have hstrict : Metric.infDist x S < dist x q₀ := by
      have hle : Metric.infDist x S ≤ dist x q₀ :=
        Metric.infDist_le_dist_of_mem hq₀S
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hqproj : IsMetricProjection S x q₀ := ⟨hq₀S, heq.symm⟩
      have hqeq : q₀ = p := by
        simpa [p] using (uniqueProjectionPoint_unique (S := S) hx).2 q₀ hqproj
      have hzero : dist q₀ p = 0 := by simp [hqeq]
      linarith
    refine ⟨(dist x q₀ - Metric.infDist x S) / 2, ?_, ?_⟩
    · linarith
    · intro q hqK
      have hmin_forall :
          ∀ q ∈ K, (fun q : E d => dist x q) q₀ ≤
            (fun q : E d => dist x q) q :=
        isMinOn_iff.mp hq₀min
      have hmin_le : dist x q₀ ≤ dist x q := hmin_forall q hqK
      nlinarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro q hqK
    exact False.elim (hKne ⟨q, hqK⟩)

/-- If `q` is the selected projection of a nearby point `y`, then its distance
to `x` is bounded above by the minimum distance at `x` plus twice `dist y x`. -/
lemma dist_base_uniqueProjectionPoint_le
    {d : ℕ} {S : Set (E d)} {x y : E d}
    (hx : x ∈ UniqueProjectionDomain S)
    (hy : y ∈ UniqueProjectionDomain S) :
    dist x (uniqueProjectionPoint S y) ≤
      Metric.infDist x S + 2 * dist y x := by
  let p := uniqueProjectionPoint S x
  let q := uniqueProjectionPoint S y
  have hpS : p ∈ S := by
    simpa [p] using uniqueProjectionPoint_mem (S := S) hx
  have hyq : dist y q = Metric.infDist y S := by
    simpa [q] using uniqueProjectionPoint_dist_eq_infDist (S := S) hy
  have hxp : dist x p = Metric.infDist x S := by
    simpa [p] using uniqueProjectionPoint_dist_eq_infDist (S := S) hx
  have htri_xyq : dist x q ≤ dist x y + dist y q := dist_triangle x y q
  have hinf_y_le : Metric.infDist y S ≤ dist y p :=
    Metric.infDist_le_dist_of_mem hpS
  have hyp_le : dist y p ≤ dist y x + dist x p := dist_triangle y x p
  calc
    dist x (uniqueProjectionPoint S y) = dist x q := rfl
    _ ≤ dist x y + dist y q := htri_xyq
    _ = dist x y + Metric.infDist y S := by rw [hyq]
    _ ≤ dist x y + dist y p := by
      nlinarith
    _ ≤ dist x y + (dist y x + dist x p) := by
      nlinarith
    _ = Metric.infDist x S + 2 * dist y x := by
      rw [hxp, dist_comm x y]
      ring

/-- Federer 4.8(4): for a closed set, the nearest-point selector is continuous
on the unique-projection domain `Unp(S)`. -/
theorem uniqueProjectionPoint_continuousOn
    {d : ℕ} {S : Set (E d)}
    (hclosed : IsClosed S) :
    ContinuousOn (uniqueProjectionPoint S) (UniqueProjectionDomain S) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  let R : ℝ := 2 * Metric.infDist x S + 2
  rcases exists_gap_on_farProjectionCandidates
      (S := S) hclosed hx (R := R) hε with
    ⟨η, hηpos, hηgap⟩
  refine ⟨min 1 (η / 4), lt_min zero_lt_one (by positivity), ?_⟩
  intro y hy hyx_lt
  by_contra hnot
  have hεle :
      ε ≤ dist (uniqueProjectionPoint S y) (uniqueProjectionPoint S x) :=
    le_of_not_gt hnot
  have hyx_lt_one : dist y x < 1 :=
    lt_of_lt_of_le hyx_lt (min_le_left _ _)
  have hyx_lt_eta4 : dist y x < η / 4 :=
    lt_of_lt_of_le hyx_lt (min_le_right _ _)
  have hclosedBall :
      uniqueProjectionPoint S y ∈ Metric.closedBall (uniqueProjectionPoint S x) R := by
    simpa [R] using uniqueProjectionPoint_mem_closedBall_near
      (S := S) hx hy hyx_lt_one
  have hfar :
      uniqueProjectionPoint S y ∈
        farProjectionCandidates S (uniqueProjectionPoint S x) R ε := by
    exact ⟨⟨uniqueProjectionPoint_mem (S := S) hy, hclosedBall⟩, hεle⟩
  have hlower :
      Metric.infDist x S + η ≤ dist x (uniqueProjectionPoint S y) :=
    hηgap (uniqueProjectionPoint S y) hfar
  have hupper :
      dist x (uniqueProjectionPoint S y) ≤
        Metric.infDist x S + 2 * dist y x :=
    dist_base_uniqueProjectionPoint_le (S := S) hx hy
  have hsmall : 2 * dist y x < η := by
    nlinarith
  nlinarith

/-- On the unique-projection domain of a closed set, points outside the set
have positive distance from the set. -/
theorem infDist_pos_of_uniqueProjectionDomain_not_mem
    {d : ℕ} {S : Set (E d)} {x : E d}
    (hclosed : IsClosed S)
    (hx : x ∈ UniqueProjectionDomain S)
    (hxS : x ∉ S) :
    0 < Metric.infDist x S := by
  have hS_ne : S.Nonempty :=
    ⟨uniqueProjectionPoint S x, uniqueProjectionPoint_mem (S := S) hx⟩
  exact (hclosed.notMem_iff_infDist_pos hS_ne).1 hxS

/-- The selected projection of a point outside a closed set is not the point
itself. -/
theorem uniqueProjectionPoint_ne_self_of_not_mem
    {d : ℕ} {S : Set (E d)} {x : E d}
    (hx : x ∈ UniqueProjectionDomain S)
    (hxS : x ∉ S) :
    uniqueProjectionPoint S x ≠ x := by
  intro h
  exact hxS (by simpa [h] using uniqueProjectionPoint_mem (S := S) hx)

/-- Norm form of positive distance from the selected projection. -/
theorem norm_sub_uniqueProjectionPoint_pos_of_not_mem
    {d : ℕ} {S : Set (E d)} {x : E d}
    (hx : x ∈ UniqueProjectionDomain S)
    (hxS : x ∉ S) :
    0 < ‖x - uniqueProjectionPoint S x‖ := by
  exact norm_pos_iff.mpr (sub_ne_zero.mpr
    (Ne.symm (uniqueProjectionPoint_ne_self_of_not_mem hx hxS)))

/-- Federer's distance-gradient vector on `Unp(S) \ S`, totalized by `0`
where the distance vanishes.  On `Unp(S) \ S` this is
`(x - ξ_S x) / δ_S x`. -/
noncomputable def federerDistanceGradient
    {d : ℕ} (S : Set (E d)) (x : E d) : E d :=
  (Metric.infDist x S)⁻¹ • (x - uniqueProjectionPoint S x)

/-- On `Unp(S) \ S`, Federer's distance-gradient vector has unit norm. -/
theorem norm_federerDistanceGradient_eq_one
    {d : ℕ} {S : Set (E d)} {x : E d}
    (hx : x ∈ UniqueProjectionDomain S)
    (hxS : x ∉ S) :
    ‖federerDistanceGradient S x‖ = 1 := by
  have hnorm_pos :
      0 < ‖x - uniqueProjectionPoint S x‖ :=
    norm_sub_uniqueProjectionPoint_pos_of_not_mem hx hxS
  have hnorm_eq :
      ‖x - uniqueProjectionPoint S x‖ = Metric.infDist x S :=
    uniqueProjectionPoint_norm_eq_infDist hx
  have hδ_pos : 0 < Metric.infDist x S := by
    simpa [hnorm_eq] using hnorm_pos
  rw [federerDistanceGradient, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hδ_pos), hnorm_eq]
  exact inv_mul_cancel₀ hδ_pos.ne'

/-- On `Unp(S) \ S`, the normalized distance-gradient recovers the projection
vector after multiplying by the distance.  This is the identity
`x = ξ_S(x) + δ_S(x) grad δ_S(x)` used throughout Federer 4.8. -/
theorem uniqueProjectionPoint_add_infDist_smul_federerDistanceGradient
    {d : ℕ} {S : Set (E d)} {x : E d}
    (hx : x ∈ UniqueProjectionDomain S)
    (hxS : x ∉ S) :
    uniqueProjectionPoint S x +
        Metric.infDist x S • federerDistanceGradient S x = x := by
  have hnorm_pos :
      0 < ‖x - uniqueProjectionPoint S x‖ :=
    norm_sub_uniqueProjectionPoint_pos_of_not_mem hx hxS
  have hnorm_eq :
      ‖x - uniqueProjectionPoint S x‖ = Metric.infDist x S :=
    uniqueProjectionPoint_norm_eq_infDist hx
  have hδ_pos : 0 < Metric.infDist x S := by
    simpa [hnorm_eq] using hnorm_pos
  rw [federerDistanceGradient, smul_smul]
  have hcoef : Metric.infDist x S * (Metric.infDist x S)⁻¹ = 1 :=
    mul_inv_cancel₀ hδ_pos.ne'
  rw [hcoef, one_smul]
  abel

/-- Algebraic form of the first variation of squared norm. -/
lemma norm_add_sq_sub_norm_sq
    {d : ℕ} (a h : E d) :
    ‖a + h‖ ^ 2 - ‖a‖ ^ 2 =
      2 * ⟪a, h⟫ + ‖h‖ ^ 2 := by
  rw [norm_add_sq_real]
  ring

/-- Federer 4.8(5), projection-comparison squeeze estimate for the squared
distance remainder. -/
lemma sqInfDist_remainder_abs_le
    {d : ℕ} {S : Set (E d)} {x y : E d}
    (hx : x ∈ UniqueProjectionDomain S)
    (hy : y ∈ UniqueProjectionDomain S) :
    |(Metric.infDist y S) ^ 2 - (Metric.infDist x S) ^ 2 -
        2 * ⟪x - uniqueProjectionPoint S x, y - x⟫|
      ≤
        2 * ‖uniqueProjectionPoint S x - uniqueProjectionPoint S y‖ *
            ‖y - x‖ + ‖y - x‖ ^ 2 := by
  let p : E d := uniqueProjectionPoint S x
  let q : E d := uniqueProjectionPoint S y
  let h : E d := y - x
  have hpS : p ∈ S := by
    simpa [p] using uniqueProjectionPoint_mem (S := S) hx
  have hqS : q ∈ S := by
    simpa [q] using uniqueProjectionPoint_mem (S := S) hy
  have hδx : Metric.infDist x S = ‖x - p‖ := by
    simpa [p] using (uniqueProjectionPoint_norm_eq_infDist (S := S) hx).symm
  have hδy : Metric.infDist y S = ‖y - q‖ := by
    simpa [q] using (uniqueProjectionPoint_norm_eq_infDist (S := S) hy).symm
  have hδy_le_p : Metric.infDist y S ≤ ‖y - p‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := y) hpS
  have hδx_le_q : Metric.infDist x S ≤ ‖x - q‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x) hqS
  have hδy_sq_le_p :
      (Metric.infDist y S) ^ 2 ≤ ‖y - p‖ ^ 2 :=
    (sq_le_sq₀ Metric.infDist_nonneg (norm_nonneg _)).2 hδy_le_p
  have hδx_sq_le_q :
      (Metric.infDist x S) ^ 2 ≤ ‖x - q‖ ^ 2 :=
    (sq_le_sq₀ Metric.infDist_nonneg (norm_nonneg _)).2 hδx_le_q
  have hy_p : y - p = (x - p) + h := by
    simp [h]
  have hy_q : y - q = (x - q) + h := by
    simp [h]
  have hxq_decomp : x - q = (x - p) + (p - q) := by
    abel
  have hupper :
      (Metric.infDist y S) ^ 2 - (Metric.infDist x S) ^ 2 -
          2 * ⟪x - p, h⟫ ≤ ‖h‖ ^ 2 := by
    have hsub :
        (Metric.infDist y S) ^ 2 - (Metric.infDist x S) ^ 2
          ≤ ‖y - p‖ ^ 2 - ‖x - p‖ ^ 2 := by
      rw [hδx]
      exact sub_le_sub_right hδy_sq_le_p _
    have halg :
        ‖y - p‖ ^ 2 - ‖x - p‖ ^ 2 =
          2 * ⟪x - p, h⟫ + ‖h‖ ^ 2 := by
      rw [hy_p, norm_add_sq_sub_norm_sq]
    nlinarith
  have hlower :
      2 * ⟪p - q, h⟫ + ‖h‖ ^ 2
        ≤
          (Metric.infDist y S) ^ 2 - (Metric.infDist x S) ^ 2 -
            2 * ⟪x - p, h⟫ := by
    have hsub :
        ‖y - q‖ ^ 2 - ‖x - q‖ ^ 2
          ≤ (Metric.infDist y S) ^ 2 - (Metric.infDist x S) ^ 2 := by
      rw [hδy]
      exact sub_le_sub_left hδx_sq_le_q _
    have halg :
        ‖y - q‖ ^ 2 - ‖x - q‖ ^ 2 =
          2 * ⟪x - p, h⟫ + 2 * ⟪p - q, h⟫ + ‖h‖ ^ 2 := by
      have hinner :
          ⟪x - q, h⟫ = ⟪x - p, h⟫ + ⟪p - q, h⟫ := by
        rw [hxq_decomp, inner_add_left]
      rw [hy_q, norm_add_sq_sub_norm_sq, hinner]
      ring
    nlinarith
  let R : ℝ :=
    (Metric.infDist y S) ^ 2 - (Metric.infDist x S) ^ 2 -
      2 * ⟪x - p, h⟫
  let K : ℝ := 2 * ‖p - q‖ * ‖h‖ + ‖h‖ ^ 2
  have hK_nonneg : 0 ≤ K := by
    positivity
  have hR_le : R ≤ K := by
    have hs : 0 ≤ 2 * ‖p - q‖ * ‖h‖ := by positivity
    dsimp [R, K] at *
    nlinarith
  have hneg_le_R : -K ≤ R := by
    have hinner_abs : |⟪p - q, h⟫| ≤ ‖p - q‖ * ‖h‖ :=
      abs_real_inner_le_norm (p - q) h
    have hinner_lower : -(‖p - q‖ * ‖h‖) ≤ ⟪p - q, h⟫ :=
      (abs_le.mp hinner_abs).1
    dsimp [R, K] at *
    nlinarith [norm_nonneg h]
  have habs : |R| ≤ K := abs_le.mpr ⟨hneg_le_R, hR_le⟩
  simpa [R, K, p, q, h] using habs

/-- Quotient form of the Federer 4.8(5) squared-distance squeeze estimate. -/
lemma sqInfDist_remainder_quotient_le
    {d : ℕ} {S : Set (E d)} {x y : E d}
    (hx : x ∈ UniqueProjectionDomain S)
    (hy : y ∈ UniqueProjectionDomain S) :
    ‖y - x‖⁻¹ *
        ‖(Metric.infDist y S) ^ 2 - (Metric.infDist x S) ^ 2 -
          (((2 : ℝ) • innerSL ℝ (x - uniqueProjectionPoint S x)) (y - x))‖
      ≤
        2 * ‖uniqueProjectionPoint S x - uniqueProjectionPoint S y‖ +
          ‖y - x‖ := by
  have habs := sqInfDist_remainder_abs_le (S := S) hx hy
  have hnorm :
      ‖(Metric.infDist y S) ^ 2 - (Metric.infDist x S) ^ 2 -
          (((2 : ℝ) • innerSL ℝ (x - uniqueProjectionPoint S x)) (y - x))‖
        ≤
          2 * ‖uniqueProjectionPoint S x - uniqueProjectionPoint S y‖ *
              ‖y - x‖ + ‖y - x‖ ^ 2 := by
    simpa [Real.norm_eq_abs, innerSL_apply_apply, inner_sub_left] using habs
  by_cases hzero : ‖y - x‖ = 0
  · have hyx : y = x := by
      exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
    simp [hyx]
  · have hpos : 0 < ‖y - x‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    calc
      ‖y - x‖⁻¹ *
          ‖(Metric.infDist y S) ^ 2 - (Metric.infDist x S) ^ 2 -
            (((2 : ℝ) • innerSL ℝ (x - uniqueProjectionPoint S x)) (y - x))‖
          ≤ ‖y - x‖⁻¹ *
              (2 * ‖uniqueProjectionPoint S x - uniqueProjectionPoint S y‖ *
                  ‖y - x‖ + ‖y - x‖ ^ 2) := by
            exact mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hpos.le)
      _ = 2 * ‖uniqueProjectionPoint S x - uniqueProjectionPoint S y‖ +
            ‖y - x‖ := by
            field_simp [hzero]

/-- Federer 4.8(5), squared-distance form: on the interior of Federer's
unique-projection domain, the squared distance has derivative
`2 (x - ξ_A x)`.

This is the standard theorem obtained from the continuity of the nearest-point
map and the two-sided projection inequalities. -/
theorem hasFDerivAt_sqInfDist_uniqueProjectionDomain
    {d : ℕ} {S : Set (E d)} {x : E d}
    (hclosed : IsClosed S)
    (hx_int : x ∈ interior (UniqueProjectionDomain S)) :
    HasFDerivAt (fun y : E d => (Metric.infDist y S) ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - uniqueProjectionPoint S x)) x := by
  rw [hasFDerivAt_iff_tendsto]
  have hx_unp : x ∈ UniqueProjectionDomain S := interior_subset hx_int
  have hUnp_nhds : UniqueProjectionDomain S ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx_int) interior_subset
  have hπ_tendsto :
      Filter.Tendsto (uniqueProjectionPoint S) (𝓝 x)
        (𝓝 (uniqueProjectionPoint S x)) :=
    (uniqueProjectionPoint_continuousOn (S := S) hclosed).continuousAt
      hUnp_nhds
  have hπ_norm :
      Filter.Tendsto
        (fun y : E d =>
          ‖uniqueProjectionPoint S x - uniqueProjectionPoint S y‖)
        (𝓝 x) (𝓝 0) := by
    have hdiff :
        Filter.Tendsto
          (fun y : E d =>
            uniqueProjectionPoint S x - uniqueProjectionPoint S y)
          (𝓝 x)
          (𝓝 (uniqueProjectionPoint S x - uniqueProjectionPoint S x)) :=
      tendsto_const_nhds.sub hπ_tendsto
    simpa using hdiff.norm
  have hy_norm :
      Filter.Tendsto (fun y : E d => ‖y - x‖) (𝓝 x) (𝓝 0) := by
    have hdiff :
        Filter.Tendsto (fun y : E d => y - x) (𝓝 x) (𝓝 (x - x)) :=
      (continuous_id.tendsto x).sub tendsto_const_nhds
    simpa using hdiff.norm
  have hmajor :
      Filter.Tendsto
        (fun y : E d =>
          2 * ‖uniqueProjectionPoint S x - uniqueProjectionPoint S y‖ +
            ‖y - x‖)
        (𝓝 x) (𝓝 0) := by
    simpa using (hπ_norm.const_mul 2).add hy_norm
  refine squeeze_zero' ?_ ?_ hmajor
  · exact Filter.Eventually.of_forall fun y =>
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
  · filter_upwards [hUnp_nhds] with y hy
    exact sqInfDist_remainder_quotient_le
      (S := S) hx_unp hy

/-- Federer 4.8(5), distance form away from the set.  This is derived from
the squared-distance formula by differentiating the square root. -/
theorem hasFDerivAt_infDist_uniqueProjectionDomain
    {d : ℕ} {S : Set (E d)} {x : E d}
    (hclosed : IsClosed S)
    (hx_int : x ∈ interior (UniqueProjectionDomain S))
    (hxS : x ∉ S) :
    HasFDerivAt (fun y : E d => Metric.infDist y S)
      (innerSL ℝ ((Metric.infDist x S)⁻¹ •
        (x - uniqueProjectionPoint S x))) x := by
  have hx_unp : x ∈ UniqueProjectionDomain S := interior_subset hx_int
  have hδ_pos : 0 < Metric.infDist x S :=
    infDist_pos_of_uniqueProjectionDomain_not_mem hclosed hx_unp hxS
  have hδ_ne : (Metric.infDist x S) ^ 2 ≠ 0 := by
    positivity
  have hsqrt :=
    (hasFDerivAt_sqInfDist_uniqueProjectionDomain
      (S := S) hclosed hx_int).sqrt hδ_ne
  have hfun : (fun y : E d => √((Metric.infDist y S) ^ 2)) =
      fun y : E d => Metric.infDist y S := by
    funext y
    exact Real.sqrt_sq Metric.infDist_nonneg
  rw [hfun] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext v
  rw [Real.sqrt_sq hδ_pos.le]
  simp
  field_simp [hδ_pos.ne']

/-- Federer 4.8(5), distance form written with Federer's normalized
distance-gradient field. -/
theorem hasFDerivAt_infDist_uniqueProjectionDomain_gradient
    {d : ℕ} {S : Set (E d)} {x : E d}
    (hclosed : IsClosed S)
    (hx_int : x ∈ interior (UniqueProjectionDomain S))
    (hxS : x ∉ S) :
    HasFDerivAt (fun y : E d => Metric.infDist y S)
      (innerSL ℝ (federerDistanceGradient S x)) x := by
  simpa [federerDistanceGradient] using
    hasFDerivAt_infDist_uniqueProjectionDomain
      (S := S) hclosed hx_int hxS

/-- Federer's normalized distance-gradient is continuous on
`interior Unp(S) \ S`. -/
theorem federerDistanceGradient_continuousOn
    {d : ℕ} {S : Set (E d)}
    (hclosed : IsClosed S) :
    ContinuousOn (federerDistanceGradient S)
      (interior (UniqueProjectionDomain S) \ S) := by
  have hπ : ContinuousOn (uniqueProjectionPoint S)
      (interior (UniqueProjectionDomain S) \ S) :=
    (uniqueProjectionPoint_continuousOn (S := S) hclosed).mono
      (fun _ hx => interior_subset hx.1)
  have hδ : ContinuousOn (fun x : E d => Metric.infDist x S)
      (interior (UniqueProjectionDomain S) \ S) :=
    (Metric.continuous_infDist_pt S).continuousOn
  have hδ_inv : ContinuousOn
      (fun x : E d => (Metric.infDist x S)⁻¹)
      (interior (UniqueProjectionDomain S) \ S) :=
    hδ.inv₀ (by
      intro x hx
      have hx_unp : x ∈ UniqueProjectionDomain S :=
        interior_subset hx.1
      exact ne_of_gt
        (infDist_pos_of_uniqueProjectionDomain_not_mem
          hclosed hx_unp hx.2))
  have hvec : ContinuousOn
      (fun x : E d => x - uniqueProjectionPoint S x)
      (interior (UniqueProjectionDomain S) \ S) :=
    continuousOn_id.sub hπ
  exact hδ_inv.smul hvec

/-- Local reach upgrades any metric projection inside the local reach ball to a
unique metric projection. -/
theorem HasLocalReachAtLeast.uniqueMetricProjection_of_metricProjection
    {d : ℕ} {S : Set (E d)} {τ : ℝ} {p z : E d}
    (hlocal : HasLocalReachAtLeast S p τ)
    (hz : dist z p < τ)
    (hproj : IsMetricProjection S z p) :
    IsUniqueMetricProjection S z p := by
  refine ⟨hproj, ?_⟩
  intro q hq
  rcases hlocal.2.2 z hz with ⟨q0, hq0, huniq⟩
  exact (huniq q hq).trans (huniq p hproj).symm

/-- Local reach transports to smaller balls centered at nearby points of the
set.  This is the elementary localization used in Federer 4.8 arguments. -/
theorem HasLocalReachAtLeast.of_mem_of_dist_add_lt
    {d : ℕ} {S : Set (E d)} {τ σ : ℝ} {p q : E d}
    (hlocal : HasLocalReachAtLeast S p τ)
    (hqS : q ∈ S) (hσ_pos : 0 < σ)
    (hσ : dist q p + σ < τ) :
    HasLocalReachAtLeast S q σ := by
  refine ⟨hqS, hσ_pos, ?_⟩
  intro z hzq
  have hzqp : dist z p ≤ dist z q + dist q p := dist_triangle z q p
  have hzτ : dist z p < τ := by
    nlinarith
  exact hlocal.2.2 z hzτ

/-- Distance from a point on a unit normal ray to its base point. -/
theorem dist_normal_ray_base_of_unit
    {d : ℕ} {p u : E d} {ρ : ℝ}
    (hu_norm : ‖u‖ = 1) (hρ_nonneg : 0 ≤ ρ) :
    dist (p + ρ • u) p = ρ := by
  rw [dist_eq_norm]
  have hsub : p + ρ • u - p = ρ • u := by abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ_nonneg,
    hu_norm, mul_one]

/-- Elementary lower-radius ray persistence: if `p` is nearest to
`p + σ u`, then it is also nearest to every point `p + ρ u` with
`0 ≤ ρ ≤ σ`.  This is the downward part of Federer 4.8(6), requiring no reach
or closedness. -/
theorem normalRay_metricProjection_of_le_radius
    {d : ℕ} {S : Set (E d)} {p u : E d} {ρ σ : ℝ}
    (hu_norm : ‖u‖ = 1)
    (hρ_nonneg : 0 ≤ ρ) (hρσ : ρ ≤ σ)
    (hproj : IsMetricProjection S (p + σ • u) p) :
    IsMetricProjection S (p + ρ • u) p := by
  have hσ_nonneg : 0 ≤ σ := hρ_nonneg.trans hρσ
  have hσρ_nonneg : 0 ≤ σ - ρ := sub_nonneg.mpr hρσ
  have hdist_σp : dist (p + σ • u) p = σ :=
    dist_normal_ray_base_of_unit hu_norm hσ_nonneg
  have hdist_ρp : dist (p + ρ • u) p = ρ :=
    dist_normal_ray_base_of_unit hu_norm hρ_nonneg
  have hdist_σρ : dist (p + σ • u) (p + ρ • u) = σ - ρ := by
    rw [dist_eq_norm]
    have hsub : p + σ • u - (p + ρ • u) = (σ - ρ) • u := by
      module
    rw [hsub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hσρ_nonneg, hu_norm, mul_one]
  refine ⟨hproj.1, ?_⟩
  have hle_inf : dist (p + ρ • u) p ≤ Metric.infDist (p + ρ • u) S := by
    rw [Metric.le_infDist ⟨p, hproj.1⟩]
    intro q hqS
    have hσ_le_q : dist (p + σ • u) p ≤ dist (p + σ • u) q := by
      calc
        dist (p + σ • u) p = Metric.infDist (p + σ • u) S := hproj.2
        _ ≤ dist (p + σ • u) q := Metric.infDist_le_dist_of_mem hqS
    have htri :
        dist (p + σ • u) q ≤
          dist (p + σ • u) (p + ρ • u) + dist (p + ρ • u) q :=
      dist_triangle _ _ _
    have hρ_le_q : ρ ≤ dist (p + ρ • u) q := by
      nlinarith
    simpa [hdist_ρp] using hρ_le_q
  exact le_antisymm hle_inf (Metric.infDist_le_dist_of_mem hproj.1)

/-- At a projected point on a unit ray, `infDist` is the ray radius. -/
theorem infDist_normalRay_eq_radius_of_metricProjection
    {d : ℕ} {S : Set (E d)} {p u : E d} {ρ : ℝ}
    (hu_norm : ‖u‖ = 1) (hρ_nonneg : 0 ≤ ρ)
    (hproj : IsMetricProjection S (p + ρ • u) p) :
    Metric.infDist (p + ρ • u) S = ρ := by
  calc
    Metric.infDist (p + ρ • u) S = dist (p + ρ • u) p := hproj.2.symm
    _ = ρ := dist_normal_ray_base_of_unit hu_norm hρ_nonneg

/-- A positive-radius projected point on a unit ray is outside the set. -/
theorem normalRay_point_not_mem_of_pos_metricProjection
    {d : ℕ} {S : Set (E d)} {p u : E d} {ρ : ℝ}
    (hu_norm : ‖u‖ = 1) (hρ_pos : 0 < ρ)
    (hproj : IsMetricProjection S (p + ρ • u) p) :
    p + ρ • u ∉ S := by
  intro hzS
  have hρ_eq_zero : ρ = 0 := by
    calc
      ρ = Metric.infDist (p + ρ • u) S :=
        (infDist_normalRay_eq_radius_of_metricProjection
          hu_norm hρ_pos.le hproj).symm
      _ = 0 := Metric.infDist_zero_of_mem hzS
  linarith

/-- For a fixed ray, the set of radii at which the base point is a metric
projection is closed.  This is the closed part of the Federer 4.8(6)
continuation argument. -/
theorem isClosed_setOf_normalRay_metricProjection
    {d : ℕ} {S : Set (E d)} {p u : E d} :
    IsClosed {ρ : ℝ | IsMetricProjection S (p + ρ • u) p} := by
  by_cases hpS : p ∈ S
  · have hcenter : Continuous fun ρ : ℝ => p + ρ • u :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hdist : Continuous fun ρ : ℝ => dist (p + ρ • u) p :=
      hcenter.dist continuous_const
    have hinf : Continuous fun ρ : ℝ => Metric.infDist (p + ρ • u) S :=
      (Metric.continuous_infDist_pt S).comp hcenter
    simpa [IsMetricProjection, hpS] using isClosed_eq hdist hinf
  · have hempty :
        {ρ : ℝ | IsMetricProjection S (p + ρ • u) p} = ∅ := by
      ext ρ
      simp [IsMetricProjection, hpS]
    rw [hempty]
    exact isClosed_empty

/-- A compact-interval continuation principle.  If a predicate holds at the
left endpoint, is closed on `[σ, ρ]`, and can always be extended a little to
the right before `ρ`, then it holds at `ρ`. -/
theorem rightContinuationOn_Icc
    {σ ρ : ℝ} (hσρ : σ ≤ ρ) {P : ℝ → Prop}
    (hσ : P σ)
    (hclosed : IsClosed {t : ℝ | t ∈ Set.Icc σ ρ ∧ P t})
    (hstep : ∀ t : ℝ, t ∈ Set.Icc σ ρ → t < ρ → P t →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ s : ℝ, t ≤ s → s < min ρ (t + ε) → P s) :
    P ρ := by
  let K : Set ℝ := {t : ℝ | t ∈ Set.Icc σ ρ ∧ P t}
  have hKcompact : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (by simpa [K] using hclosed)
      (by
        intro t ht
        exact ht.1)
  have hKne : K.Nonempty :=
    ⟨σ, by simp [K, hσρ, hσ]⟩
  rcases hKcompact.exists_isMaxOn hKne continuous_id.continuousOn with
    ⟨m, hmK, hmmax⟩
  have hmmax_forall : ∀ t ∈ K, t ≤ m := by
    simpa using isMaxOn_iff.mp hmmax
  by_cases hmρ : m = ρ
  · simpa [hmρ, K] using hmK.2
  · have hm_ltρ : m < ρ := lt_of_le_of_ne hmK.1.2 hmρ
    rcases hstep m hmK.1 hm_ltρ hmK.2 with ⟨ε, hε_pos, hε_step⟩
    let M : ℝ := min ρ (m + ε)
    have hmM : m < M := by
      dsimp [M]
      exact lt_min hm_ltρ (by linarith)
    have hMρ : M ≤ ρ := by
      dsimp [M]
      exact min_le_left _ _
    let s : ℝ := (m + M) / 2
    have hms_le : m ≤ s := by
      dsimp [s]
      linarith
    have hm_lt_s : m < s := by
      dsimp [s]
      linarith
    have hsM : s < M := by
      dsimp [s]
      linarith
    have hsP : P s := hε_step s hms_le (by simpa [M] using hsM)
    have hsK : s ∈ K := by
      refine ⟨⟨?_, ?_⟩, hsP⟩
      · exact hmK.1.1.trans hms_le
      · exact (le_of_lt hsM).trans hMρ
    have hs_le_m : s ≤ m := hmmax_forall s hsK
    linarith

/-- The Federer normal cone is closed under nonnegative scalar multiplication. -/
theorem federerNormalCone_smul_of_nonneg
    {d : ℕ} {S : Set (E d)} {p v : E d} {a : ℝ}
    (hv : v ∈ FedererNormalConeAt S p) (ha : 0 ≤ a) :
    a • v ∈ FedererNormalConeAt S p := by
  intro w hw
  rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos ha (hv w hw)

/-- Elementary form of the nearest-point inequality: if `p` is nearest to
`p + v`, then every secant `q - p` from `p` into the set satisfies the usual
quadratic support inequality with radius `‖v‖`. -/
theorem metricProjection_inner_le_sq_half
    {d : ℕ} {S : Set (E d)} {p v q : E d}
    (hproj : IsMetricProjection S (p + v) p) (hqS : q ∈ S) :
    ⟪v, q - p⟫ ≤ ‖q - p‖ ^ 2 / 2 := by
  have hdist_le : dist (p + v) p ≤ dist (p + v) q := by
    calc
      dist (p + v) p = Metric.infDist (p + v) S := hproj.2
      _ ≤ dist (p + v) q := Metric.infDist_le_dist_of_mem hqS
  have hsquare :
      ‖v‖ ^ 2 ≤ ‖v - (q - p)‖ ^ 2 := by
    have hsq := (sq_le_sq₀ (dist_nonneg) (dist_nonneg)).2 hdist_le
    have hpdist : dist (p + v) p = ‖v‖ := by
      rw [dist_eq_norm]
      have hsub : p + v - p = v := by abel
      rw [hsub]
    have hqdist : dist (p + v) q = ‖v - (q - p)‖ := by
      rw [dist_eq_norm]
      have hsub : p + v - q = v - (q - p) := by abel
      rw [hsub]
    simpa [hpdist, hqdist] using hsq
  have hexpand :
      ‖v - (q - p)‖ ^ 2 =
        ‖v‖ ^ 2 - 2 * ⟪v, q - p⟫ + ‖q - p‖ ^ 2 := by
    rw [norm_sub_sq_real]
  nlinarith

/-- Converse quadratic-support form of the nearest-point inequality. -/
theorem isMetricProjection_of_inner_le_sq_half
    {d : ℕ} {S : Set (E d)} {p v : E d}
    (hpS : p ∈ S)
    (hsupport : ∀ q : E d, q ∈ S →
      ⟪v, q - p⟫ ≤ ‖q - p‖ ^ 2 / 2) :
    IsMetricProjection S (p + v) p := by
  refine ⟨hpS, ?_⟩
  have hdist_p : dist (p + v) p = ‖v‖ := by
    rw [dist_eq_norm]
    have hsub : p + v - p = v := by abel
    rw [hsub]
  have hle_inf : dist (p + v) p ≤ Metric.infDist (p + v) S := by
    rw [Metric.le_infDist ⟨p, hpS⟩]
    intro q hqS
    rw [hdist_p, dist_eq_norm]
    have htarget :
        ‖v‖ ^ 2 ≤ ‖p + v - q‖ ^ 2 := by
      have hexpand :
          ‖p + v - q‖ ^ 2 =
            ‖v‖ ^ 2 - 2 * ⟪v, q - p⟫ + ‖q - p‖ ^ 2 := by
        have hsub : p + v - q = v - (q - p) := by abel
        rw [hsub, norm_sub_sq_real]
      have hsupport_q := hsupport q hqS
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 htarget
  exact le_antisymm hle_inf (Metric.infDist_le_dist_of_mem hpS)

/-- The metric-projection vector set at a fixed base point is convex.  This is
the elementary convexity part of Federer 4.8(2). -/
theorem metricProjectionVector_convex_combo
    {d : ℕ} {S : Set (E d)} {p v w : E d} {a b : ℝ}
    (ha_nonneg : 0 ≤ a) (hb_nonneg : 0 ≤ b) (hab : a + b = 1)
    (hv : IsMetricProjection S (p + v) p)
    (hw : IsMetricProjection S (p + w) p) :
    IsMetricProjection S (p + (a • v + b • w)) p := by
  refine isMetricProjection_of_inner_le_sq_half hv.1 ?_
  intro q hqS
  have hv_support := metricProjection_inner_le_sq_half hv hqS
  have hw_support := metricProjection_inner_le_sq_half hw hqS
  have hB_nonneg : 0 ≤ ‖q - p‖ ^ 2 / 2 := by positivity
  calc
    ⟪a • v + b • w, q - p⟫
        = a * ⟪v, q - p⟫ + b * ⟪w, q - p⟫ := by
          simp [inner_add_left, real_inner_smul_left]
    _ ≤ a * (‖q - p‖ ^ 2 / 2) +
        b * (‖q - p‖ ^ 2 / 2) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hv_support ha_nonneg)
            (mul_le_mul_of_nonneg_left hw_support hb_nonneg)
    _ = ‖q - p‖ ^ 2 / 2 := by
          rw [← add_mul, hab, one_mul]

/-- Federer 4.8(2): every metric-projection vector is normal to the set at the
base point.

This is one of the two standard geometric facts behind the exterior-ball source:
projection vectors are contained in Federer's normal cone. -/
theorem metricProjection_vector_mem_federerNormalCone
    {d : ℕ} {S : Set (E d)} {p v : E d}
    (hproj : IsMetricProjection S (p + v) p) :
    v ∈ FedererNormalConeAt S p := by
  intro w hw
  rcases hw with rfl | htan
  · simp
  by_contra hnot
  let A : ℝ := ⟪v, w⟫
  have hA_pos : 0 < A := lt_of_not_ge hnot
  let D : ℝ := ‖v‖ + ‖w‖ + 1
  have hD_pos : 0 < D := by
    dsimp [D]
    positivity
  let ε : ℝ := A / (4 * D)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    positivity
  rcases htan ε hε_pos with
    ⟨q, hqS, hq_norm_pos, hq_norm_lt, hsecant_lt⟩
  let s : E d := (‖w‖ / ‖q - p‖) • (q - p)
  have hsecant_bound :
      ⟪v, s⟫ ≤ ‖w‖ * ‖q - p‖ / 2 := by
    have hq_support :
        ⟪v, q - p⟫ ≤ ‖q - p‖ ^ 2 / 2 :=
      metricProjection_inner_le_sq_half hproj hqS
    have hcoef_nonneg : 0 ≤ ‖w‖ / ‖q - p‖ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hq_support hcoef_nonneg
    have hs_inner :
        ⟪v, s⟫ = (‖w‖ / ‖q - p‖) * ⟪v, q - p⟫ := by
      simp [s, real_inner_smul_right]
    have hright :
        (‖w‖ / ‖q - p‖) * (‖q - p‖ ^ 2 / 2) =
          ‖w‖ * ‖q - p‖ / 2 := by
      field_simp [hq_norm_pos.ne']
    simpa [hs_inner, hright] using hmul
  have hsecant_small : ⟪v, s⟫ < D * ε := by
    have hterm_lt : ‖w‖ * ‖q - p‖ / 2 < D * ε := by
      dsimp [D]
      nlinarith [hq_norm_lt, norm_nonneg v, norm_nonneg w, hε_pos]
    exact lt_of_le_of_lt hsecant_bound hterm_lt
  have herr_bound : ⟪v, w - s⟫ < D * ε := by
    have hinner_le : ⟪v, w - s⟫ ≤ ‖v‖ * ‖w - s‖ :=
      real_inner_le_norm v (w - s)
    have herr_lt : ‖w - s‖ < ε := by
      simpa [s] using hsecant_lt
    have hterm_lt : ‖v‖ * ‖w - s‖ < D * ε := by
      dsimp [D]
      nlinarith [herr_lt, norm_nonneg v, norm_nonneg w, hε_pos]
    exact lt_of_le_of_lt hinner_le hterm_lt
  have hdecomp : A = ⟪v, s⟫ + ⟪v, w - s⟫ := by
    dsimp [A]
    rw [← inner_add_right]
    congr 1
    abel
  have hA_lt : A < 2 * D * ε := by
    nlinarith
  have htwoDε : 2 * D * ε = A / 2 := by
    dsimp [ε]
    field_simp [hD_pos.ne']
    ring
  nlinarith

/-- The explicitly included vertex of the projected radius cone. -/
theorem projectedNormalConeAtRadius_zero_mem
    {d : ℕ} {S : Set (E d)} {p : E d} {r : ℝ} :
    (0 : E d) ∈ ProjectedNormalConeAtRadius S p r :=
  Or.inl rfl

/-- The projected radius cone is closed under nonnegative scalar
multiplication, directly from its conic definition. -/
theorem projectedNormalConeAtRadius_smul_mem
    {d : ℕ} {S : Set (E d)} {p : E d} {r a : ℝ} {x : E d}
    (ha_nonneg : 0 ≤ a)
    (hx : x ∈ ProjectedNormalConeAtRadius S p r) :
    a • x ∈ ProjectedNormalConeAtRadius S p r := by
  rcases hx with rfl | ⟨b, v, hb_pos, hv_projected, rfl⟩
  · simp [projectedNormalConeAtRadius_zero_mem]
  · by_cases ha_zero : a = 0
    · left
      simp [ha_zero]
    · right
      refine ⟨a * b, v, ?_, hv_projected, ?_⟩
      · exact mul_pos (lt_of_le_of_ne ha_nonneg (Ne.symm ha_zero)) hb_pos
      · rw [smul_smul]

/-- The fixed-radius projected-vector slice is closed. -/
theorem radiusProjectionVectorSet_isClosed
    {d : ℕ} {S : Set (E d)} {p : E d} {r : ℝ} :
    IsClosed (RadiusProjectionVectorSet S p r) := by
  by_cases hpS : p ∈ S
  · have hendpoint : Continuous fun v : E d => p + v :=
      continuous_const.add continuous_id
    have hdist : Continuous fun v : E d => dist (p + v) p :=
      hendpoint.dist continuous_const
    have hinf : Continuous fun v : E d => Metric.infDist (p + v) S :=
      (Metric.continuous_infDist_pt S).comp hendpoint
    have hnorm_eq : IsClosed {v : E d | ‖v‖ = r} :=
      isClosed_eq continuous_norm continuous_const
    have hdist_eq :
        IsClosed {v : E d | dist (p + v) p = Metric.infDist (p + v) S} :=
      isClosed_eq hdist hinf
    simpa [RadiusProjectionVectorSet, ProjectedNormalVectorAtRadius,
      IsMetricProjection, hpS] using! hnorm_eq.inter hdist_eq
  · have hempty : RadiusProjectionVectorSet S p r = ∅ := by
      ext v
      simp [RadiusProjectionVectorSet, ProjectedNormalVectorAtRadius,
        IsMetricProjection, hpS]
    rw [hempty]
    exact isClosed_empty

/-- Nonzero points of the projected cone radially normalize to the fixed-radius
projected-vector slice. -/
theorem cone_nonzero_radial_mem_radiusProjectionVectorSet
    {d : ℕ} {S : Set (E d)} {p w : E d} {r : ℝ}
    (hr_pos : 0 < r)
    (hw : w ∈ ProjectedNormalConeAtRadius S p r)
    (hw_ne : w ≠ 0) :
    (r / ‖w‖) • w ∈ RadiusProjectionVectorSet S p r := by
  rcases hw with hzero | ⟨a, v, ha_pos, hv, rfl⟩
  · exact (hw_ne hzero).elim
  have hv_norm : ‖v‖ = r := hv.1
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hnorm_w : ‖a • v‖ = a * r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos, hv_norm]
  have hscale : r / ‖a • v‖ * a = 1 := by
    rw [hnorm_w]
    field_simp [ha_ne, hr_pos.ne']
  have hradial : (r / ‖a • v‖) • (a • v) = v := by
    rw [smul_smul, hscale, one_smul]
  simpa [RadiusProjectionVectorSet, hradial] using hv

/-- A nonzero vector whose radial normalization is a projected radius vector
belongs to the projected cone. -/
theorem projectedNormalConeAtRadius_mem_of_radial_mem_radiusProjectionVectorSet
    {d : ℕ} {S : Set (E d)} {p w : E d} {r : ℝ}
    (hr_pos : 0 < r) (hw_ne : w ≠ 0)
    (hradial : (r / ‖w‖) • w ∈ RadiusProjectionVectorSet S p r) :
    w ∈ ProjectedNormalConeAtRadius S p r := by
  right
  refine ⟨‖w‖ / r, (r / ‖w‖) • w, ?_, hradial, ?_⟩
  · positivity
  · have hw_norm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    rw [smul_smul]
    have hscale : ‖w‖ / r * (r / ‖w‖) = 1 := by
      field_simp [hr_pos.ne', hw_norm_ne]
    rw [hscale, one_smul]

/-- The radial normalization map is continuous away from the origin. -/
theorem radialMap_continuousAt_of_ne
    {d : ℕ} {r : ℝ} {x : E d} (hx_ne : x ≠ 0) :
    ContinuousAt (fun w : E d => (r / ‖w‖) • w) x := by
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
  exact
    ((continuousAt_const.div continuous_norm.continuousAt hnorm_ne).smul
      continuousAt_id)

/-- Closedness of the projected cone, proved by radial normalization to the
closed fixed-radius slice away from the explicitly included origin. -/
theorem projectedNormalConeAtRadius_isClosed_aux
    {d : ℕ} {S : Set (E d)} {r : ℝ} {p x : E d}
    (hr_pos : 0 < r)
    (hx_closure : x ∈ closure (ProjectedNormalConeAtRadius S p r)) :
    x ∈ ProjectedNormalConeAtRadius S p r := by
  by_cases hx_zero : x = 0
  · exact Or.inl hx_zero
  · have hbase_closed : IsClosed (RadiusProjectionVectorSet S p r) :=
      radiusProjectionVectorSet_isClosed
    have hradial_closure :
        (r / ‖x‖) • x ∈ closure (RadiusProjectionVectorSet S p r) := by
      have hf_tendsto :
          Filter.Tendsto (fun y : E d => (r / ‖y‖) • y) (𝓝 x)
            (𝓝 ((r / ‖x‖) • x)) :=
        (radialMap_continuousAt_of_ne (r := r) hx_zero).tendsto
      refine mem_closure_of_frequently_of_tendsto ?_ hf_tendsto
      have hfreq_cone :
          ∃ᶠ y in 𝓝 x, y ∈ ProjectedNormalConeAtRadius S p r :=
        mem_closure_iff_frequently.mp hx_closure
      have heventually_ne : ∀ᶠ y in 𝓝 x, y ≠ 0 :=
        isOpen_ne.mem_nhds hx_zero
      exact (hfreq_cone.and_eventually heventually_ne).mono
        (fun y hy =>
          cone_nonzero_radial_mem_radiusProjectionVectorSet
            hr_pos hy.1 hy.2)
    have hradial_mem :
        (r / ‖x‖) • x ∈ RadiusProjectionVectorSet S p r :=
      hbase_closed.closure_subset hradial_closure
    exact
      projectedNormalConeAtRadius_mem_of_radial_mem_radiusProjectionVectorSet
        hr_pos hx_zero hradial_mem

/-- Standard convex-analysis source: a closed convex cone contains its
inner-product bipolar.  This is the finite-dimensional bipolar/separation
theorem for closed convex cones. -/
theorem bipolar_subset_of_isClosedConvexCone
    {d : ℕ} {C : Set (E d)}
    (hC : IsClosedConvexCone C) :
    PolarCone (PolarCone C) ⊆ C := by
  intro x hx_bipolar
  by_contra hxC
  let K : ProperCone ℝ (E d) :=
    { carrier := C
      zero_mem' := hC.2.1
      add_mem' := fun {x y} hx hy => hC.2.2.2 x hx y hy
      smul_mem' := fun c {x} hx => hC.2.2.1 c c.2 x hx
      isClosed' := hC.1 }
  have hxK : x ∉ K := hxC
  obtain ⟨y, hy_nonneg, hxy_lt⟩ := K.hyperplane_separation' hxK
  have hneg_y_polar : -y ∈ PolarCone C := by
    intro c hc
    have hcy : 0 ≤ ⟪c, y⟫ := hy_nonneg c hc
    rw [real_inner_comm, inner_neg_right]
    linarith
  have hx_neg_y : ⟪x, -y⟫ ≤ 0 :=
    hx_bipolar (-y) hneg_y_polar
  have hxy_nonneg : 0 ≤ ⟪x, y⟫ := by
    rw [inner_neg_right] at hx_neg_y
    linarith
  exact hxy_lt.not_ge hxy_nonneg

/-- Federer 4.8(12), structural closedness part: the projected radius cone is
closed.  Positive reach plays no role here — closedness of the cone is a
property of the radius alone. -/
theorem projectedNormalConeAtRadius_isClosed
    {d : ℕ} {S : Set (E d)} {r : ℝ} {p : E d}
    (hr_pos : 0 < r) :
    IsClosed (ProjectedNormalConeAtRadius S p r) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  exact projectedNormalConeAtRadius_isClosed_aux
    (S := S) (p := p) hr_pos hx

/-- Radial normalization is unchanged by positive scalar multiplication. -/
theorem radial_normalization_pos_smul
    {d : ℕ} {r a : ℝ} {z : E d}
    (ha_pos : 0 < a) (hz_ne : z ≠ 0) :
    (r / ‖a • z‖) • (a • z) = (r / ‖z‖) • z := by
  have hz_norm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos]
  rw [smul_smul]
  have hscale : r / (a * ‖z‖) * a = r / ‖z‖ := by
    field_simp [ha_pos.ne', hz_norm_ne]
  rw [hscale]

/-- Elementary norm part of radial extension: normalizing a nonzero vector to
radius `r` really gives a vector of norm `r`. -/
theorem norm_radial_extension_to_radius
    {d : ℕ} {r : ℝ} {z : E d}
    (hr_pos : 0 < r) (hz_ne : z ≠ 0) :
    ‖(r / ‖z‖) • z‖ = r := by
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  rw [norm_smul, Real.norm_eq_abs]
  have hquot_pos : 0 < r / ‖z‖ := div_pos hr_pos hz_norm_pos
  rw [abs_of_pos hquot_pos]
  exact div_mul_cancel₀ r hz_norm_pos.ne'

/-- First compactness step in the standard Peano proof.

Around a point of the open domain of a continuous vector field, there is a
closed ball contained in the domain on which the vector field is bounded.
This is the setup for Euler polygonal approximations in Peano's theorem. -/
theorem peano_compact_closedBall_bound
    {d : ℕ} {V : Set (E d)} {G : E d → E d} {y : E d}
    (hV_open : IsOpen V)
    (hyV : y ∈ V)
    (hG_cont : ContinuousOn G V) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      Metric.closedBall y ρ ⊆ V ∧
      (∀ z : E d, z ∈ Metric.closedBall y ρ → ‖G z‖ ≤ C) := by
  rcases Metric.isOpen_iff.mp hV_open y hyV with
    ⟨ε, hε_pos, hε_subset⟩
  let ρ : ℝ := ε / 2
  have hρ_pos : 0 < ρ := half_pos hε_pos
  have hclosed_subset : Metric.closedBall y ρ ⊆ V := by
    intro z hz
    have hzy_lt : dist z y < ε := by
      have hzy_le : dist z y ≤ ρ := by
        simpa [Metric.mem_closedBall] using hz
      dsimp [ρ] at hzy_le
      nlinarith
    exact hε_subset (by simpa [Metric.mem_ball] using hzy_lt)
  have hK : IsCompact (Metric.closedBall y ρ) :=
    isCompact_closedBall y ρ
  have hG_cont_ball : ContinuousOn G (Metric.closedBall y ρ) :=
    hG_cont.mono hclosed_subset
  rcases hK.exists_bound_of_continuousOn hG_cont_ball with
    ⟨C, hC⟩
  have hy_closed : y ∈ Metric.closedBall y ρ := by
    simpa [Metric.mem_closedBall] using hρ_pos.le
  have hC_nonneg : 0 ≤ C :=
    (norm_nonneg (G y)).trans (hC y hy_closed)
  exact ⟨ρ, C, hρ_pos, hC_nonneg, hclosed_subset, hC⟩

/-- Time-scale bookkeeping for Peano's Euler-polygon proof.

If the vector field is bounded by `C` on a ball of radius `ρ`, choose a
positive time `ε` so that any curve with speed at most `C` and duration at
most `ε` moves by at most `ρ`. -/
theorem peano_time_radius_of_bound
    {ρ C : ℝ} (hρ_pos : 0 < ρ) (hC_nonneg : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ C * ε ≤ ρ := by
  let ε : ℝ := min 1 (ρ / (C + 1))
  have hden_pos : 0 < C + 1 := by linarith
  have hfrac_pos : 0 < ρ / (C + 1) := div_pos hρ_pos hden_pos
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact lt_min zero_lt_one hfrac_pos
  have hε_le_one : ε ≤ 1 := by
    dsimp [ε]
    exact min_le_left _ _
  have hε_le_frac : ε ≤ ρ / (C + 1) := by
    dsimp [ε]
    exact min_le_right _ _
  have hfrac_nonneg : 0 ≤ ρ / (C + 1) := hfrac_pos.le
  have hC_le_den : C ≤ C + 1 := by linarith
  have hmove : C * ε ≤ ρ := by
    calc
      C * ε ≤ C * (ρ / (C + 1)) :=
        mul_le_mul_of_nonneg_left hε_le_frac hC_nonneg
      _ ≤ (C + 1) * (ρ / (C + 1)) :=
        mul_le_mul_of_nonneg_right hC_le_den hfrac_nonneg
      _ = ρ := by
        field_simp [hden_pos.ne']
  exact ⟨ε, hε_pos, hε_le_one, hmove⟩

/-- Uniform-continuity input for the Euler-polygon limit in Peano's theorem.

Once the vector field has been restricted to the compact closed ball chosen
above, continuity upgrades to uniform continuity by Heine--Cantor. -/
theorem peano_uniformContinuousOn_closedBall
    {d : ℕ} {V : Set (E d)} {G : E d → E d} {y : E d} {ρ : ℝ}
    (hball_subset : Metric.closedBall y ρ ⊆ V)
    (hG_cont : ContinuousOn G V) :
    UniformContinuousOn G (Metric.closedBall y ρ) := by
  exact
    (isCompact_closedBall y ρ).uniformContinuousOn_of_continuous
      (hG_cont.mono hball_subset)

/-- Mesh size for the Euler polygonal approximations in Peano's theorem. -/
noncomputable def peanoEulerStep (ε : ℝ) (n : ℕ) : ℝ :=
  ε / ((n : ℝ) + 1)

/-- Left endpoint of the Euler mesh interval containing `t`. -/
noncomputable def peanoEulerLag (ε : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  peanoEulerStep ε n * (Nat.floor (t / peanoEulerStep ε n) : ℝ)

theorem peanoEulerStep_pos
    {ε : ℝ} (hε_pos : 0 < ε) (n : ℕ) :
    0 < peanoEulerStep ε n := by
  dsimp [peanoEulerStep]
  positivity

theorem peanoEulerStep_nonneg
    {ε : ℝ} (hε_nonneg : 0 ≤ ε) (n : ℕ) :
    0 ≤ peanoEulerStep ε n := by
  dsimp [peanoEulerStep]
  positivity

theorem peanoEulerStep_tendsto_zero
    (ε : ℝ) :
    Filter.Tendsto (peanoEulerStep ε) Filter.atTop (𝓝 0) := by
  simpa [peanoEulerStep, div_eq_mul_inv] using!
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε

theorem peanoEulerLag_le_self
    {ε : ℝ} (hε_pos : 0 < ε) (n : ℕ) {t : ℝ} (ht_nonneg : 0 ≤ t) :
    peanoEulerLag ε n t ≤ t := by
  have hstep_pos : 0 < peanoEulerStep ε n :=
    peanoEulerStep_pos hε_pos n
  have hquot_nonneg : 0 ≤ t / peanoEulerStep ε n :=
    div_nonneg ht_nonneg hstep_pos.le
  calc
    peanoEulerLag ε n t
        = peanoEulerStep ε n *
            (Nat.floor (t / peanoEulerStep ε n) : ℝ) := rfl
    _ ≤ peanoEulerStep ε n * (t / peanoEulerStep ε n) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le hquot_nonneg) hstep_pos.le
    _ = t := by
        field_simp [hstep_pos.ne']

theorem self_lt_peanoEulerLag_add_step
    {ε : ℝ} (hε_pos : 0 < ε) (n : ℕ) (t : ℝ) :
    t < peanoEulerLag ε n t + peanoEulerStep ε n := by
  have hstep_pos : 0 < peanoEulerStep ε n :=
    peanoEulerStep_pos hε_pos n
  calc
    t = peanoEulerStep ε n * (t / peanoEulerStep ε n) := by
        field_simp [hstep_pos.ne']
    _ < peanoEulerStep ε n *
          ((Nat.floor (t / peanoEulerStep ε n) : ℝ) + 1) :=
        mul_lt_mul_of_pos_left
          (Nat.lt_floor_add_one (t / peanoEulerStep ε n)) hstep_pos
    _ = peanoEulerLag ε n t + peanoEulerStep ε n := by
        rw [peanoEulerLag]
        ring

theorem abs_sub_peanoEulerLag_le_step
    {ε : ℝ} (hε_pos : 0 < ε) (n : ℕ) {t : ℝ} (ht_nonneg : 0 ≤ t) :
    |t - peanoEulerLag ε n t| ≤ peanoEulerStep ε n := by
  have hlag_le : peanoEulerLag ε n t ≤ t :=
    peanoEulerLag_le_self hε_pos n ht_nonneg
  have hlt : t < peanoEulerLag ε n t + peanoEulerStep ε n :=
    self_lt_peanoEulerLag_add_step hε_pos n t
  have hnonneg : 0 ≤ t - peanoEulerLag ε n t :=
    sub_nonneg.mpr hlag_le
  have hle : t - peanoEulerLag ε n t ≤ peanoEulerStep ε n := by
    linarith
  simpa [abs_of_nonneg hnonneg] using hle

theorem peanoEulerLag_mem_Icc
    {ε : ℝ} (hε_pos : 0 < ε) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) ε) :
    peanoEulerLag ε n t ∈ Set.Icc (0 : ℝ) ε := by
  have hstep_pos : 0 < peanoEulerStep ε n :=
    peanoEulerStep_pos hε_pos n
  have hlag_nonneg : 0 ≤ peanoEulerLag ε n t := by
    rw [peanoEulerLag]
    positivity
  have hlag_le_t : peanoEulerLag ε n t ≤ t :=
    peanoEulerLag_le_self hε_pos n ht.1
  exact ⟨hlag_nonneg, hlag_le_t.trans ht.2⟩

theorem peanoEulerLag_div_step
    {ε : ℝ} (hε_pos : 0 < ε) (n : ℕ) (t : ℝ) :
    peanoEulerLag ε n t / peanoEulerStep ε n =
      (Nat.floor (t / peanoEulerStep ε n) : ℝ) := by
  have hstep_pos : 0 < peanoEulerStep ε n :=
    peanoEulerStep_pos hε_pos n
  rw [peanoEulerLag]
  field_simp [hstep_pos.ne']

theorem peanoEulerLag_floor_eq
    {ε : ℝ} (hε_pos : 0 < ε) (n : ℕ) (t : ℝ) :
    Nat.floor (peanoEulerLag ε n t / peanoEulerStep ε n) =
      Nat.floor (t / peanoEulerStep ε n) := by
  rw [peanoEulerLag_div_step hε_pos n t]
  exact
    Nat.floor_natCast (R := ℝ)
      (Nat.floor (t / peanoEulerStep ε n))

theorem peanoEulerLag_idem
    {ε : ℝ} (hε_pos : 0 < ε) (n : ℕ) (t : ℝ) :
    peanoEulerLag ε n (peanoEulerLag ε n t) =
      peanoEulerLag ε n t := by
  rw [peanoEulerLag]
  rw [peanoEulerLag_floor_eq hε_pos n t]
  rfl

theorem peanoEulerLag_of_floor_eq
    {ε : ℝ} {n k : ℕ} {t : ℝ}
    (hfloor : Nat.floor (t / peanoEulerStep ε n) = k) :
    peanoEulerLag ε n t = peanoEulerStep ε n * (k : ℝ) := by
  rw [peanoEulerLag, hfloor]

theorem peanoEulerFloor_le_steps
    {ε : ℝ} (hε_pos : 0 < ε) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) ε) :
    Nat.floor (t / peanoEulerStep ε n) ≤ n + 1 := by
  have hstep_pos : 0 < peanoEulerStep ε n :=
    peanoEulerStep_pos hε_pos n
  have hquot_le : t / peanoEulerStep ε n ≤ ((n + 1 : ℕ) : ℝ) := by
    calc
      t / peanoEulerStep ε n
          ≤ ε / peanoEulerStep ε n :=
            div_le_div_of_nonneg_right ht.2 hstep_pos.le
      _ = (n : ℝ) + 1 := by
        dsimp [peanoEulerStep]
        field_simp [hε_pos.ne']
      _ = ((n + 1 : ℕ) : ℝ) := by
        norm_num
  exact Nat.floor_le_of_le hquot_le

theorem peanoEulerFloor_eq_of_mem_current_cell
    {ε : ℝ} (hε_pos : 0 < ε) (n : ℕ) {t s : ℝ}
    (ht_nonneg : 0 ≤ t)
    (hts : t ≤ s)
    (hs_lt : s < peanoEulerLag ε n t + peanoEulerStep ε n) :
    Nat.floor (s / peanoEulerStep ε n) =
      Nat.floor (t / peanoEulerStep ε n) := by
  let k : ℕ := Nat.floor (t / peanoEulerStep ε n)
  have hstep_pos : 0 < peanoEulerStep ε n :=
    peanoEulerStep_pos hε_pos n
  have htquot_nonneg : 0 ≤ t / peanoEulerStep ε n :=
    div_nonneg ht_nonneg hstep_pos.le
  have hlower : (k : ℝ) ≤ s / peanoEulerStep ε n := by
    calc
      (k : ℝ) ≤ t / peanoEulerStep ε n := by
        dsimp [k]
        exact Nat.floor_le htquot_nonneg
      _ ≤ s / peanoEulerStep ε n :=
        div_le_div_of_nonneg_right hts hstep_pos.le
  have hs_lt_mul :
      s < peanoEulerStep ε n * ((k : ℝ) + 1) := by
    dsimp [k] at hs_lt ⊢
    rw [peanoEulerLag] at hs_lt
    linarith
  have hupper : s / peanoEulerStep ε n < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hstep_pos]
    calc
      s < peanoEulerStep ε n * ((k : ℝ) + 1) := hs_lt_mul
      _ = ((k : ℝ) + 1) * peanoEulerStep ε n := by ring
  exact Nat.floor_eq_on_Ico k (s / peanoEulerStep ε n)
    ⟨hlower, hupper⟩

theorem peanoEulerStep_mul_steps
    (ε : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * peanoEulerStep ε n = ε := by
  dsimp [peanoEulerStep]
  field_simp
  norm_num [Nat.cast_add, Nat.cast_one]
  ring

theorem nat_mul_peanoEulerStep_le
    {ε : ℝ} (hε_nonneg : 0 ≤ ε) {n k : ℕ}
    (hk : k ≤ n + 1) :
    (k : ℝ) * peanoEulerStep ε n ≤ ε := by
  have hstep_nonneg : 0 ≤ peanoEulerStep ε n :=
    peanoEulerStep_nonneg hε_nonneg n
  have hk_real : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast hk
  calc
    (k : ℝ) * peanoEulerStep ε n
        ≤ ((n + 1 : ℕ) : ℝ) * peanoEulerStep ε n :=
          mul_le_mul_of_nonneg_right hk_real hstep_nonneg
    _ = ε := peanoEulerStep_mul_steps ε n

/-- Euler-node recursion in the standard Peano proof.  For fixed mesh `n`,
`peanoEulerNode G y ε n k` is the `k`-th polygon vertex. -/
def peanoEulerNode
    {d : ℕ} (G : E d → E d) (y : E d) (ε : ℝ) (n : ℕ) :
    ℕ → E d
  | 0 => y
  | k + 1 =>
      peanoEulerNode G y ε n k +
        peanoEulerStep ε n • G (peanoEulerNode G y ε n k)

@[simp]
theorem peanoEulerNode_zero
    {d : ℕ} (G : E d → E d) (y : E d) (ε : ℝ) (n : ℕ) :
    peanoEulerNode G y ε n 0 = y := rfl

@[simp]
theorem peanoEulerNode_succ
    {d : ℕ} (G : E d → E d) (y : E d) (ε : ℝ) (n k : ℕ) :
    peanoEulerNode G y ε n (k + 1) =
      peanoEulerNode G y ε n k +
        peanoEulerStep ε n • G (peanoEulerNode G y ε n k) := rfl

/-- Euler polygonal approximation in Peano's theorem.  Between two adjacent
mesh vertices this is the affine segment with slope frozen at the left
endpoint. -/
noncomputable def peanoEulerPolygon
    {d : ℕ} (G : E d → E d) (y : E d) (ε : ℝ) (n : ℕ)
    (t : ℝ) : E d :=
  let k : ℕ := Nat.floor (t / peanoEulerStep ε n)
  peanoEulerNode G y ε n k +
    (t - peanoEulerLag ε n t) • G (peanoEulerNode G y ε n k)

@[simp]
theorem peanoEulerPolygon_zero
    {d : ℕ} {G : E d → E d} {y : E d} {ε : ℝ} {n : ℕ}
    (hε_pos : 0 < ε) :
    peanoEulerPolygon G y ε n 0 = y := by
  have hstep_pos : 0 < peanoEulerStep ε n :=
    peanoEulerStep_pos hε_pos n
  have hfloor : Nat.floor ((0 : ℝ) / peanoEulerStep ε n) = 0 := by
    simp
  have hlag0 : peanoEulerLag ε n 0 = 0 := by
    rw [peanoEulerLag, hfloor]
    simp
  simp [peanoEulerPolygon, hlag0]

theorem peanoEulerPolygon_lag
    {d : ℕ} {G : E d → E d} {y : E d} {ε : ℝ} {n : ℕ}
    (hε_pos : 0 < ε) (t : ℝ) :
    peanoEulerPolygon G y ε n (peanoEulerLag ε n t) =
      peanoEulerNode G y ε n
        (Nat.floor (t / peanoEulerStep ε n)) := by
  have hfloor :
      Nat.floor
          (peanoEulerLag ε n t / peanoEulerStep ε n) =
        Nat.floor (t / peanoEulerStep ε n) :=
    peanoEulerLag_floor_eq hε_pos n t
  have hidem :
      peanoEulerLag ε n (peanoEulerLag ε n t) =
        peanoEulerLag ε n t :=
    peanoEulerLag_idem hε_pos n t
  simp [peanoEulerPolygon, hfloor, hidem]

/-- On a closed mesh cell the Euler polygon agrees with the corresponding
affine segment.  The right endpoint is assigned by `Nat.floor` to the next
cell, so this lemma includes the endpoint compatibility calculation
`x_{k+1}=x_k+hG(x_k)`. -/
theorem peanoEulerPolygon_eq_on_cell
    {d : ℕ} {G : E d → E d} {y : E d} {ε : ℝ} {n k : ℕ}
    (hε_pos : 0 < ε) :
    Set.EqOn
      (peanoEulerPolygon G y ε n)
      (fun s : ℝ =>
        peanoEulerNode G y ε n k +
          (s - (k : ℝ) * peanoEulerStep ε n) •
            G (peanoEulerNode G y ε n k))
      (Set.Icc ((k : ℝ) * peanoEulerStep ε n)
        (((k + 1 : ℕ) : ℝ) * peanoEulerStep ε n)) := by
  intro s hs
  have hstep_pos : 0 < peanoEulerStep ε n :=
    peanoEulerStep_pos hε_pos n
  rcases lt_or_eq_of_le hs.2 with hs_lt | hs_eq
  · have hlower : (k : ℝ) ≤ s / peanoEulerStep ε n := by
      rw [le_div_iff₀ hstep_pos]
      simpa [mul_comm] using hs.1
    have hupper : s / peanoEulerStep ε n < (k : ℝ) + 1 := by
      rw [div_lt_iff₀ hstep_pos]
      calc
        s < (((k + 1 : ℕ) : ℝ) * peanoEulerStep ε n) := hs_lt
        _ = ((k : ℝ) + 1) * peanoEulerStep ε n := by
          norm_num [Nat.cast_add, Nat.cast_one]
    have hfloor :
        Nat.floor (s / peanoEulerStep ε n) = k :=
      Nat.floor_eq_on_Ico k (s / peanoEulerStep ε n)
        ⟨hlower, hupper⟩
    have hlag :
        peanoEulerLag ε n s =
          peanoEulerStep ε n * (k : ℝ) :=
      peanoEulerLag_of_floor_eq hfloor
    simp [peanoEulerPolygon, hfloor, hlag, mul_comm]
  · have hs_eq' :
        s = ((k + 1 : ℕ) : ℝ) * peanoEulerStep ε n := hs_eq
    have hquot :
        s / peanoEulerStep ε n = ((k + 1 : ℕ) : ℝ) := by
      rw [hs_eq']
      field_simp [hstep_pos.ne']
    have hfloor :
        Nat.floor (s / peanoEulerStep ε n) = k + 1 := by
      rw [hquot]
      exact Nat.floor_natCast (R := ℝ) (k + 1)
    have hlag :
        peanoEulerLag ε n s =
          peanoEulerStep ε n * ((k + 1 : ℕ) : ℝ) :=
      peanoEulerLag_of_floor_eq hfloor
    have hsub_zero : s - peanoEulerLag ε n s = 0 := by
      rw [hlag, hs_eq']
      norm_num [Nat.cast_add, Nat.cast_one]
      ring
    have hcoef :
        s - (k : ℝ) * peanoEulerStep ε n = peanoEulerStep ε n := by
      rw [hs_eq']
      norm_num [Nat.cast_add, Nat.cast_one]
      ring
    calc
      peanoEulerPolygon G y ε n s
          = peanoEulerNode G y ε n (k + 1) := by
            simp [peanoEulerPolygon, hfloor, hsub_zero]
      _ = peanoEulerNode G y ε n k +
            peanoEulerStep ε n •
              G (peanoEulerNode G y ε n k) := rfl
      _ = peanoEulerNode G y ε n k +
            (s - (k : ℝ) * peanoEulerStep ε n) •
              G (peanoEulerNode G y ε n k) := by
            rw [hcoef]

theorem peanoEulerPolygon_continuousOn_cell
    {d : ℕ} {G : E d → E d} {y : E d} {ε : ℝ} {n k : ℕ}
    (hε_pos : 0 < ε) :
    ContinuousOn
      (peanoEulerPolygon G y ε n)
      (Set.Icc ((k : ℝ) * peanoEulerStep ε n)
        (((k + 1 : ℕ) : ℝ) * peanoEulerStep ε n)) := by
  let cell : Set ℝ :=
    Set.Icc ((k : ℝ) * peanoEulerStep ε n)
      (((k + 1 : ℕ) : ℝ) * peanoEulerStep ε n)
  let affine : ℝ → E d :=
    fun s : ℝ =>
      peanoEulerNode G y ε n k +
        (s - (k : ℝ) * peanoEulerStep ε n) •
          G (peanoEulerNode G y ε n k)
  have hscalar :
      ContinuousOn
        (fun s : ℝ => s - (k : ℝ) * peanoEulerStep ε n)
        cell :=
    continuousOn_id.sub continuousOn_const
  have haffine : ContinuousOn affine cell :=
    continuousOn_const.add (hscalar.smul continuousOn_const)
  exact haffine.congr (peanoEulerPolygon_eq_on_cell hε_pos)

theorem peanoEulerPolygon_continuousOn_prefix
    {d : ℕ} {G : E d → E d} {y : E d} {ε : ℝ} {n : ℕ}
    (hε_pos : 0 < ε) :
    ∀ m : ℕ,
      ContinuousOn
        (peanoEulerPolygon G y ε n)
        (Set.Icc (0 : ℝ)
          (((m + 1 : ℕ) : ℝ) * peanoEulerStep ε n))
  | 0 => by
      simpa using
        (peanoEulerPolygon_continuousOn_cell
          (G := G) (y := y) (ε := ε) (n := n) (k := 0) hε_pos)
  | m + 1 => by
      have hstep_pos : 0 < peanoEulerStep ε n :=
        peanoEulerStep_pos hε_pos n
      have hprev :
          ContinuousOn
            (peanoEulerPolygon G y ε n)
            (Set.Icc (0 : ℝ)
              (((m + 1 : ℕ) : ℝ) * peanoEulerStep ε n)) :=
        peanoEulerPolygon_continuousOn_prefix hε_pos m
      have hcell :
          ContinuousOn
            (peanoEulerPolygon G y ε n)
            (Set.Icc (((m + 1 : ℕ) : ℝ) * peanoEulerStep ε n)
              (((m + 2 : ℕ) : ℝ) * peanoEulerStep ε n)) := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
          (peanoEulerPolygon_continuousOn_cell
            (G := G) (y := y) (ε := ε) (n := n) (k := m + 1)
            hε_pos)
      have hleft_nonneg :
          (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * peanoEulerStep ε n :=
        mul_nonneg (Nat.cast_nonneg _) hstep_pos.le
      have hright_le :
          ((m + 1 : ℕ) : ℝ) * peanoEulerStep ε n ≤
            ((m + 2 : ℕ) : ℝ) * peanoEulerStep ε n := by
        have hm : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ (m + 1)
        exact mul_le_mul_of_nonneg_right hm hstep_pos.le
      have hunion :
          ContinuousOn
            (peanoEulerPolygon G y ε n)
            (Set.Icc (0 : ℝ)
                (((m + 1 : ℕ) : ℝ) * peanoEulerStep ε n) ∪
              Set.Icc (((m + 1 : ℕ) : ℝ) * peanoEulerStep ε n)
                (((m + 2 : ℕ) : ℝ) * peanoEulerStep ε n)) :=
        hprev.union_of_isClosed hcell isClosed_Icc isClosed_Icc
      rw [Set.Icc_union_Icc_eq_Icc hleft_nonneg hright_le] at hunion
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hunion

theorem peanoEulerPolygon_continuousOn
    {d : ℕ} {G : E d → E d} {y : E d} {ε : ℝ} {n : ℕ}
    (hε_pos : 0 < ε) :
    ContinuousOn
      (peanoEulerPolygon G y ε n)
      (Set.Icc (0 : ℝ) ε) := by
  have hprefix :=
    peanoEulerPolygon_continuousOn_prefix
      (G := G) (y := y) (ε := ε) (n := n) hε_pos n
  have hend :
      ((n : ℝ) + 1) * peanoEulerStep ε n = ε := by
    calc
      ((n : ℝ) + 1) * peanoEulerStep ε n
          = ((n + 1 : ℕ) : ℝ) * peanoEulerStep ε n := by
            norm_num [Nat.cast_add, Nat.cast_one]
      _ = ε := peanoEulerStep_mul_steps ε n
  simpa [hend] using hprefix

/-- A point of an Euler polygon is at most one partial mesh edge away from
the left endpoint of its mesh interval. -/
theorem peanoEulerPolygon_dist_node_le
    {d : ℕ} {G : E d → E d} {y : E d} {ε C : ℝ} {n : ℕ}
    {t : ℝ}
    (hε_pos : 0 < ε)
    (ht_nonneg : 0 ≤ t)
    (hG_bound :
      ‖G (peanoEulerNode G y ε n
        (Nat.floor (t / peanoEulerStep ε n)))‖ ≤ C) :
    dist (peanoEulerPolygon G y ε n t)
        (peanoEulerNode G y ε n
          (Nat.floor (t / peanoEulerStep ε n))) ≤
      C * (t - peanoEulerLag ε n t) := by
  have hlag_le : peanoEulerLag ε n t ≤ t :=
    peanoEulerLag_le_self hε_pos n ht_nonneg
  have hnonneg : 0 ≤ t - peanoEulerLag ε n t :=
    sub_nonneg.mpr hlag_le
  calc
    dist (peanoEulerPolygon G y ε n t)
        (peanoEulerNode G y ε n
          (Nat.floor (t / peanoEulerStep ε n)))
        = ‖(t - peanoEulerLag ε n t) •
            G (peanoEulerNode G y ε n
              (Nat.floor (t / peanoEulerStep ε n)))‖ := by
          rw [dist_eq_norm, peanoEulerPolygon]
          abel_nf
    _ = (t - peanoEulerLag ε n t) *
          ‖G (peanoEulerNode G y ε n
            (Nat.floor (t / peanoEulerStep ε n)))‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    _ ≤ (t - peanoEulerLag ε n t) * C :=
          mul_le_mul_of_nonneg_left hG_bound hnonneg
    _ = C * (t - peanoEulerLag ε n t) := by ring

/-- One Euler edge has length bounded by `C h` when the vector field at the
left endpoint is bounded by `C`. -/
theorem peanoEulerNode_dist_succ_le
    {d : ℕ} {G : E d → E d} {y : E d} {ε C : ℝ} {n k : ℕ}
    (hε_nonneg : 0 ≤ ε)
    (hG_bound : ‖G (peanoEulerNode G y ε n k)‖ ≤ C) :
    dist (peanoEulerNode G y ε n (k + 1))
        (peanoEulerNode G y ε n k) ≤ C * peanoEulerStep ε n := by
  have hstep_nonneg : 0 ≤ peanoEulerStep ε n :=
    peanoEulerStep_nonneg hε_nonneg n
  calc
    dist (peanoEulerNode G y ε n (k + 1))
        (peanoEulerNode G y ε n k)
        = ‖peanoEulerStep ε n •
            G (peanoEulerNode G y ε n k)‖ := by
          rw [dist_eq_norm, peanoEulerNode_succ]
          abel_nf
    _ = peanoEulerStep ε n *
          ‖G (peanoEulerNode G y ε n k)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hstep_nonneg]
    _ ≤ peanoEulerStep ε n * C :=
          mul_le_mul_of_nonneg_left hG_bound hstep_nonneg
    _ = C * peanoEulerStep ε n := by ring

/-- Distance of an Euler vertex from the initial point, assuming all earlier
vector-field values are bounded. -/
theorem peanoEulerNode_dist_le
    {d : ℕ} {G : E d → E d} {y : E d} {ε C : ℝ} {n k : ℕ}
    (hε_nonneg : 0 ≤ ε)
    (hG_bound : ∀ j : ℕ, j < k →
      ‖G (peanoEulerNode G y ε n j)‖ ≤ C) :
    dist (peanoEulerNode G y ε n k) y ≤
      C * ((k : ℝ) * peanoEulerStep ε n) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hprev_bound :
          ∀ j : ℕ, j < k →
            ‖G (peanoEulerNode G y ε n j)‖ ≤ C := by
        intro j hj
        exact hG_bound j (Nat.lt_trans hj (Nat.lt_succ_self k))
      have hprev :
          dist (peanoEulerNode G y ε n k) y ≤
            C * ((k : ℝ) * peanoEulerStep ε n) :=
        ih hprev_bound
      have hedge :
          dist (peanoEulerNode G y ε n (k + 1))
              (peanoEulerNode G y ε n k) ≤
            C * peanoEulerStep ε n :=
        peanoEulerNode_dist_succ_le hε_nonneg
          (hG_bound k (Nat.lt_succ_self k))
      calc
        dist (peanoEulerNode G y ε n (k + 1)) y
            ≤ dist (peanoEulerNode G y ε n (k + 1))
                (peanoEulerNode G y ε n k) +
              dist (peanoEulerNode G y ε n k) y :=
              dist_triangle _ _ _
        _ ≤ C * peanoEulerStep ε n +
              C * ((k : ℝ) * peanoEulerStep ε n) :=
              add_le_add hedge hprev
        _ = C * (((k + 1 : ℕ) : ℝ) * peanoEulerStep ε n) := by
              norm_num [Nat.cast_add, Nat.cast_one]
              ring

/-- Euler vertices stay in the compact ball as long as `G` is bounded there
and the time horizon satisfies `C ε ≤ ρ`. -/
theorem peanoEulerNode_mem_closedBall
    {d : ℕ} {G : E d → E d} {y : E d} {ε ρ C : ℝ} {n k : ℕ}
    (hε_nonneg : 0 ≤ ε)
    (hC_nonneg : 0 ≤ C)
    (hG_bound : ∀ z : E d, z ∈ Metric.closedBall y ρ → ‖G z‖ ≤ C)
    (hmove : C * ε ≤ ρ)
    (hk : k ≤ n + 1) :
    peanoEulerNode G y ε n k ∈ Metric.closedBall y ρ := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      have hprev_bound :
          ∀ j : ℕ, j < k →
            ‖G (peanoEulerNode G y ε n j)‖ ≤ C := by
        intro j hj
        have hj_le_steps : j ≤ n + 1 := le_trans (Nat.le_of_lt hj) hk
        exact hG_bound _ (ih j hj hj_le_steps)
      have hdist :
          dist (peanoEulerNode G y ε n k) y ≤
            C * ((k : ℝ) * peanoEulerStep ε n) :=
        peanoEulerNode_dist_le hε_nonneg hprev_bound
      have htime :
          (k : ℝ) * peanoEulerStep ε n ≤ ε :=
        nat_mul_peanoEulerStep_le hε_nonneg hk
      have hdist_le_ρ :
          dist (peanoEulerNode G y ε n k) y ≤ ρ := by
        calc
          dist (peanoEulerNode G y ε n k) y
              ≤ C * ((k : ℝ) * peanoEulerStep ε n) := hdist
          _ ≤ C * ε := mul_le_mul_of_nonneg_left htime hC_nonneg
          _ ≤ ρ := hmove
      simpa [Metric.mem_closedBall, dist_comm] using hdist_le_ρ

/-- The full Euler polygon remains in the compact ball chosen in Peano's
proof. -/
theorem peanoEulerPolygon_mem_closedBall
    {d : ℕ} {G : E d → E d} {y : E d} {ε ρ C : ℝ} {n : ℕ}
    (hε_pos : 0 < ε)
    (hC_nonneg : 0 ≤ C)
    (hG_bound : ∀ z : E d, z ∈ Metric.closedBall y ρ → ‖G z‖ ≤ C)
    (hmove : C * ε ≤ ρ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) ε) :
    peanoEulerPolygon G y ε n t ∈ Metric.closedBall y ρ := by
  let k : ℕ := Nat.floor (t / peanoEulerStep ε n)
  have hk : k ≤ n + 1 := by
    dsimp [k]
    exact peanoEulerFloor_le_steps hε_pos n ht
  have hnode_mem :
      peanoEulerNode G y ε n k ∈ Metric.closedBall y ρ :=
    peanoEulerNode_mem_closedBall hε_pos.le hC_nonneg hG_bound hmove hk
  have hprev_bound :
      ∀ j : ℕ, j < k →
        ‖G (peanoEulerNode G y ε n j)‖ ≤ C := by
    intro j hj
    have hj_le_steps : j ≤ n + 1 := le_trans (Nat.le_of_lt hj) hk
    exact hG_bound _
      (peanoEulerNode_mem_closedBall hε_pos.le hC_nonneg hG_bound hmove
        hj_le_steps)
  have hnode_dist :
      dist (peanoEulerNode G y ε n k) y ≤
        C * ((k : ℝ) * peanoEulerStep ε n) :=
    peanoEulerNode_dist_le hε_pos.le hprev_bound
  have hedge :
      dist (peanoEulerPolygon G y ε n t)
          (peanoEulerNode G y ε n k) ≤
        C * (t - peanoEulerLag ε n t) := by
    dsimp [k]
    exact peanoEulerPolygon_dist_node_le hε_pos ht.1
      (hG_bound _ hnode_mem)
  have hlag_eq : peanoEulerLag ε n t = peanoEulerStep ε n * (k : ℝ) := by
    rfl
  have hdist_le_Ct :
      dist (peanoEulerPolygon G y ε n t) y ≤ C * t := by
    calc
      dist (peanoEulerPolygon G y ε n t) y
          ≤ dist (peanoEulerPolygon G y ε n t)
              (peanoEulerNode G y ε n k) +
            dist (peanoEulerNode G y ε n k) y :=
            dist_triangle _ _ _
      _ ≤ C * (t - peanoEulerLag ε n t) +
            C * ((k : ℝ) * peanoEulerStep ε n) :=
            add_le_add hedge hnode_dist
      _ = C * t := by
            rw [hlag_eq]
            ring
  have hCt_le : C * t ≤ C * ε :=
    mul_le_mul_of_nonneg_left ht.2 hC_nonneg
  have hdist_le_ρ : dist (peanoEulerPolygon G y ε n t) y ≤ ρ :=
    hdist_le_Ct.trans (hCt_le.trans hmove)
  simpa [Metric.mem_closedBall, dist_comm] using hdist_le_ρ

/-- On each mesh cell, the Euler polygon has the frozen Euler slope as its
right derivative. -/
theorem peanoEulerPolygon_hasDerivWithinAt_right
    {d : ℕ} {G : E d → E d} {y : E d} {ε : ℝ} {n : ℕ}
    {t : ℝ}
    (hε_pos : 0 < ε)
    (ht : t ∈ Set.Ico (0 : ℝ) ε) :
    HasDerivWithinAt
      (peanoEulerPolygon G y ε n)
      (G (peanoEulerNode G y ε n
        (Nat.floor (t / peanoEulerStep ε n))))
      (Set.Ici t) t := by
  let k : ℕ := Nat.floor (t / peanoEulerStep ε n)
  let xk : E d := peanoEulerNode G y ε n k
  let vk : E d := G xk
  let affine : ℝ → E d :=
    fun s => xk + (s - peanoEulerLag ε n t) • vk
  have hcell :
      Set.Ico t (peanoEulerLag ε n t + peanoEulerStep ε n) ∈
        𝓝[Set.Ici t] t :=
    Ico_mem_nhdsGE (self_lt_peanoEulerLag_add_step hε_pos n t)
  have hlocal :
      peanoEulerPolygon G y ε n =ᶠ[𝓝[Set.Ici t] t] affine := by
    filter_upwards [hcell] with s hs
    have hfloor_s :
        Nat.floor (s / peanoEulerStep ε n) = k := by
      dsimp [k]
      exact peanoEulerFloor_eq_of_mem_current_cell
        hε_pos n ht.1 hs.1 hs.2
    have hlag_s : peanoEulerLag ε n s = peanoEulerLag ε n t := by
      rw [peanoEulerLag, hfloor_s]
      rfl
    simp [peanoEulerPolygon, affine, xk, vk, k, hfloor_s, hlag_s]
  have hscalar :
      HasDerivWithinAt
        (fun s : ℝ => s - peanoEulerLag ε n t)
        1 (Set.Ici t) t :=
    (hasDerivWithinAt_id t (Set.Ici t)).sub_const
      (peanoEulerLag ε n t)
  have haffine :
      HasDerivWithinAt affine vk (Set.Ici t) t := by
    simpa [affine, vk, one_smul] using
      (hscalar.smul_const vk).const_add xk
  have heq_at :
      peanoEulerPolygon G y ε n t = affine t := by
    simp [peanoEulerPolygon, affine, xk, vk, k]
  simpa [xk, vk, k] using
    haffine.congr_of_eventuallyEq hlocal heq_at

/-- Equicontinuity input for Peano's Euler-polygon proof.

A family of approximate solutions with a common speed bound `C` is uniformly
Lipschitz on the time interval.  This is the Arzela-Ascoli equicontinuity
estimate used after the radius invariant. -/
theorem peano_curve_lipschitzOnWith_of_speed_bound
    {d : ℕ} {γ γ' : ℝ → E d} {ε C : ℝ}
    (hγ_cont : ContinuousOn γ (Set.Icc 0 ε))
    (hγ_deriv : ∀ t : ℝ, t ∈ Set.Ico 0 ε →
      HasDerivWithinAt γ (γ' t) (Set.Ici t) t)
    (hbound : ∀ t : ℝ, t ∈ Set.Ico 0 ε → ‖γ' t‖ ≤ C)
    (hC_nonneg : 0 ≤ C) :
    LipschitzOnWith ⟨C, hC_nonneg⟩ γ (Set.Icc 0 ε) := by
  have hordered :
      ∀ a b : ℝ, a ∈ Set.Icc 0 ε → b ∈ Set.Icc 0 ε → a ≤ b →
        dist (γ a) (γ b) ≤ (⟨C, hC_nonneg⟩ : ℝ≥0) * dist a b := by
    intro a b ha hb hab
    have hsub_Icc : Set.Icc a b ⊆ Set.Icc 0 ε := by
      intro x hx
      exact ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
    have hsub_Ico : Set.Ico a b ⊆ Set.Ico 0 ε := by
      intro x hx
      exact ⟨le_trans ha.1 hx.1, lt_of_lt_of_le hx.2 hb.2⟩
    have hγ_cont_ab : ContinuousOn γ (Set.Icc a b) :=
      hγ_cont.mono hsub_Icc
    have hγ_deriv_ab :
        ∀ x : ℝ, x ∈ Set.Ico a b →
          HasDerivWithinAt γ (γ' x) (Set.Ici x) x := by
      intro x hx
      exact hγ_deriv x (hsub_Ico hx)
    have hbound_ab :
        ∀ x : ℝ, x ∈ Set.Ico a b → ‖γ' x‖ ≤ C := by
      intro x hx
      exact hbound x (hsub_Ico hx)
    have hnorm :=
      norm_image_sub_le_of_norm_deriv_right_le_segment
        hγ_cont_ab hγ_deriv_ab hbound_ab b ⟨hab, le_rfl⟩
    calc
      dist (γ a) (γ b) = ‖γ b - γ a‖ := by
        rw [dist_eq_norm, norm_sub_rev]
      _ ≤ C * (b - a) := hnorm
      _ = (⟨C, hC_nonneg⟩ : ℝ≥0) * dist a b := by
        change C * (b - a) = C * dist a b
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab)]
        ring
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  by_cases hab : a ≤ b
  · exact hordered a b ha hb hab
  · have hba : b ≤ a := le_of_not_ge hab
    have h := hordered b a hb ha hba
    simpa [dist_comm] using! h

/-- Euler polygons have the common Lipschitz bound from Peano's proof. -/
theorem peanoEulerPolygon_lipschitzOnWith
    {d : ℕ} {G : E d → E d} {y : E d} {ε ρ C : ℝ} {n : ℕ}
    (hε_pos : 0 < ε)
    (hC_nonneg : 0 ≤ C)
    (hG_bound : ∀ z : E d, z ∈ Metric.closedBall y ρ → ‖G z‖ ≤ C)
    (hmove : C * ε ≤ ρ) :
    LipschitzOnWith ⟨C, hC_nonneg⟩
      (peanoEulerPolygon G y ε n) (Set.Icc (0 : ℝ) ε) := by
  refine
    peano_curve_lipschitzOnWith_of_speed_bound
      (γ := peanoEulerPolygon G y ε n)
      (γ' := fun t : ℝ =>
        G (peanoEulerNode G y ε n
          (Nat.floor (t / peanoEulerStep ε n))))
      (ε := ε) (C := C)
      (peanoEulerPolygon_continuousOn hε_pos) ?_ ?_ hC_nonneg
  · intro t ht
    exact peanoEulerPolygon_hasDerivWithinAt_right hε_pos ht
  · intro t ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) ε :=
      Set.Ico_subset_Icc_self ht
    exact hG_bound _
      (peanoEulerNode_mem_closedBall hε_pos.le hC_nonneg hG_bound hmove
        (peanoEulerFloor_le_steps hε_pos n ht_Icc))

/-- The lagged Euler integrand is interval-integrable.

On each mesh interval it is a frozen value of the vector field.  In Lean we
prove this as a measurable countable-valued function with a uniform bound on
the finite interval. -/
theorem peanoEulerLaggedIntegrand_intervalIntegrable
    {d : ℕ} {G : E d → E d} {y : E d} {ε ρ C : ℝ} {n : ℕ}
    (hε_pos : 0 < ε)
    (hC_nonneg : 0 ≤ C)
    (hG_bound : ∀ z : E d, z ∈ Metric.closedBall y ρ → ‖G z‖ ≤ C)
    (hmove : C * ε ≤ ρ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) ε) :
    IntervalIntegrable
      (fun s : ℝ =>
        G (peanoEulerPolygon G y ε n (peanoEulerLag ε n s)))
      volume 0 t := by
  let fstep : ℝ → E d :=
    fun s : ℝ =>
      G (peanoEulerNode G y ε n
        (Nat.floor (s / peanoEulerStep ε n)))
  have hquot_meas :
      Measurable fun s : ℝ => s / peanoEulerStep ε n := by
    fun_prop
  have hindex_meas :
      Measurable fun s : ℝ =>
        Nat.floor (s / peanoEulerStep ε n) :=
    hquot_meas.nat_floor
  have hnodeG_stronglyMeas :
      StronglyMeasurable fun k : ℕ =>
        G (peanoEulerNode G y ε n k) :=
    StronglyMeasurable.of_discrete
  have hfstep_stronglyMeas : StronglyMeasurable fstep := by
    simpa [fstep, Function.comp_def] using
      hnodeG_stronglyMeas.comp_measurable hindex_meas
  have hfinite : volume (Set.uIoc (0 : ℝ) t) < ⊤ := by
    rw [Set.uIoc_of_le ht.1]
    exact measure_Ioc_lt_top
  have hfstep_int : IntervalIntegrable fstep volume 0 t := by
    rw [intervalIntegrable_iff]
    refine
      IntegrableOn.of_bound (s := Set.uIoc (0 : ℝ) t)
        hfinite hfstep_stronglyMeas.aestronglyMeasurable C ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    refine Filter.Eventually.of_forall ?_
    intro s hs
    have hs_Ioc : s ∈ Set.Ioc (0 : ℝ) t := by
      simpa [Set.uIoc_of_le ht.1] using hs
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) ε :=
      ⟨le_of_lt hs_Ioc.1, hs_Ioc.2.trans ht.2⟩
    exact hG_bound _
      (peanoEulerNode_mem_closedBall hε_pos.le hC_nonneg hG_bound hmove
        (peanoEulerFloor_le_steps hε_pos n hs_Icc))
  exact hfstep_int.congr fun s _hs => by
    dsimp [fstep]
    rw [peanoEulerPolygon_lag hε_pos]

/-- Exact lagged integral equation for the Euler polygon. -/
theorem peanoEulerPolygon_laggedIntegralEquation
    {d : ℕ} {G : E d → E d} {y : E d} {ε ρ C : ℝ} {n : ℕ}
    (hε_pos : 0 < ε)
    (hC_nonneg : 0 ≤ C)
    (hG_bound : ∀ z : E d, z ∈ Metric.closedBall y ρ → ‖G z‖ ≤ C)
    (hmove : C * ε ≤ ρ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) ε) :
    peanoEulerPolygon G y ε n t =
      y + ∫ s in (0 : ℝ)..t,
        G (peanoEulerPolygon G y ε n (peanoEulerLag ε n s)) := by
  let γ : ℝ → E d := peanoEulerPolygon G y ε n
  let F : ℝ → E d :=
    fun s : ℝ => G (γ (peanoEulerLag ε n s))
  have hcont : ContinuousOn γ (Set.uIcc (0 : ℝ) t) := by
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) ε := by
      intro s hs
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) t := by
        simpa [Set.uIcc_of_le ht.1] using hs
      exact ⟨hs_Icc.1, hs_Icc.2.trans ht.2⟩
    exact (peanoEulerPolygon_continuousOn hε_pos).mono hsub
  have hderiv :
      ∀ x : ℝ, x ∈ Set.Ioo (min (0 : ℝ) t) (max (0 : ℝ) t) →
        HasDerivWithinAt γ (F x) (Set.Ioi x) x := by
    intro x hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) t := by
      simpa [min_eq_left ht.1, max_eq_right ht.1] using hx
    have hx_Ico : x ∈ Set.Ico (0 : ℝ) ε :=
      ⟨hx_Ioo.1.le, lt_of_lt_of_le hx_Ioo.2 ht.2⟩
    have hslope :=
      (peanoEulerPolygon_hasDerivWithinAt_right
        (G := G) (y := y) (ε := ε) (n := n)
        hε_pos hx_Ico).Ioi_of_Ici
    have htarget :
        G (peanoEulerNode G y ε n
            (Nat.floor (x / peanoEulerStep ε n))) = F x := by
      dsimp [F, γ]
      rw [peanoEulerPolygon_lag hε_pos x]
    simpa [htarget] using hslope
  have hint : IntervalIntegrable F volume 0 t := by
    dsimp [F, γ]
    exact
      peanoEulerLaggedIntegrand_intervalIntegrable
        hε_pos hC_nonneg hG_bound hmove ht
  have hFTC :
      (∫ s in (0 : ℝ)..t, F s) = γ t - γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont hderiv hint
  dsimp [F, γ] at hFTC ⊢
  rw [hFTC, peanoEulerPolygon_zero hε_pos]
  abel

/-- A continuous curve on the compact interval `[0, ε]`, packaged as a
bounded continuous map on that interval.

This is the function-space object used in the Arzela-Ascoli step of Peano's
proof. -/
noncomputable def peanoRestrictedCurveOnIcc
    {d : ℕ} {ε : ℝ} (γ : ℝ → E d)
    (hγ_cont : ContinuousOn γ (Set.Icc 0 ε)) :
    Set.Icc (0 : ℝ) ε →ᵇ E d :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t : Set.Icc (0 : ℝ) ε => γ t,
      continuousOn_iff_continuous_domRestrict.mp hγ_cont⟩

/-- Arzela-Ascoli compactness step in Peano's theorem.

Continuous curves on `[0, ε]` with a common compact range and common
Lipschitz constant have a uniformly convergent subsequence.  This is the exact
compactness extraction used after constructing Euler polygonal approximations. -/
theorem peano_ascoli_subseq_of_lipschitz_closedBall
    {d : ℕ} {ε ρ C : ℝ} {y : E d}
    (hC_nonneg : 0 ≤ C)
    (γ : ℕ → ℝ → E d)
    (hcont : ∀ n : ℕ, ContinuousOn (γ n) (Set.Icc 0 ε))
    (hrange : ∀ n : ℕ, ∀ t : ℝ, t ∈ Set.Icc 0 ε →
      γ n t ∈ Metric.closedBall y ρ)
    (hlip : ∀ n : ℕ,
      LipschitzOnWith ⟨C, hC_nonneg⟩ (γ n) (Set.Icc 0 ε)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ γLim : Set.Icc (0 : ℝ) ε →ᵇ E d,
        (∀ t : Set.Icc (0 : ℝ) ε,
          γLim t ∈ Metric.closedBall y ρ) ∧
        Filter.Tendsto
          (fun n : ℕ =>
            peanoRestrictedCurveOnIcc (γ (φ n)) (hcont (φ n)))
          Filter.atTop (𝓝 γLim) := by
  let I : Set ℝ := Set.Icc 0 ε
  let F : ℕ → I →ᵇ E d :=
    fun n => peanoRestrictedCurveOnIcc (γ n) (hcont n)
  let A : Set (I →ᵇ E d) := Set.range F
  have hin_ball :
      ∀ (f : I →ᵇ E d) (t : I), f ∈ A →
        f t ∈ Metric.closedBall y ρ := by
    intro f t hf
    rcases hf with ⟨n, rfl⟩
    exact hrange n t t.2
  have hF_lip : ∀ n : ℕ,
      LipschitzWith ⟨C, hC_nonneg⟩ ((F n : I →ᵇ E d) : I → E d) := by
    intro n
    have hn := (hlip n).to_restrict
    exact hn
  have hA_lip :
      ∀ f : A,
        LipschitzWith ⟨C, hC_nonneg⟩ ((f : I →ᵇ E d) : I → E d) := by
    intro f
    rcases f.2 with ⟨n, hn⟩
    rw [← hn]
    exact hF_lip n
  have hA_equicont :
      Equicontinuous ((↑) : A → I → E d) :=
    (LipschitzWith.uniformEquicontinuous
      (fun f : A => ((f : I →ᵇ E d) : I → E d))
      ⟨C, hC_nonneg⟩ hA_lip).equicontinuous
  have hcompact :
      IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall y ρ) (isCompact_closedBall y ρ)
      A hin_ball hA_equicont
  have hF_mem : ∀ n : ℕ, F n ∈ closure A := by
    intro n
    exact subset_closure (Set.mem_range_self n)
  rcases hcompact.tendsto_subseq hF_mem with
    ⟨γLim, _hγLim_mem, φ, hφ_mono, hlim⟩
  have hlim_range :
      ∀ t : I, γLim t ∈ Metric.closedBall y ρ := by
    intro t
    have hpoint :
        Filter.Tendsto (fun n : ℕ => (F (φ n)) t) Filter.atTop
          (𝓝 (γLim t)) := by
      exact
        ((BoundedContinuousFunction.lipschitz_eval_const (α := I) (β := E d) t).continuous.tendsto
          γLim).comp hlim
    exact (Metric.isClosed_closedBall.mem_of_tendsto hpoint)
      (Filter.Eventually.of_forall fun n =>
        hin_ball (F (φ n)) t (Set.mem_range_self (φ n)))
  refine ⟨φ, hφ_mono, γLim, hlim_range, ?_⟩
  exact hlim

/-- Uniform convergence under the Peano integral.

This is the analytic limit-passage estimate in Peano's theorem: if curves
`F n` converge uniformly to `f` on `[0, ε]`, all curves remain in the compact
ball on which `G` is uniformly continuous, then the corresponding
interval-integrals of `G ∘ F n` converge to the interval-integral of `G ∘ f`.
-/
theorem peano_integral_tendsto_of_tendstoUniformlyOn_closedBall
    {d : ℕ} {G : E d → E d} {y : E d} {ε ρ : ℝ}
    {F : ℕ → ℝ → E d} {f : ℝ → E d}
    (hG_uc : UniformContinuousOn G (Metric.closedBall y ρ))
    (hF_cont : ∀ n : ℕ, ContinuousOn (F n) (Set.Icc 0 ε))
    (hf_cont : ContinuousOn f (Set.Icc 0 ε))
    (hF_range : ∀ n : ℕ, ∀ t : ℝ, t ∈ Set.Icc 0 ε →
      F n t ∈ Metric.closedBall y ρ)
    (hf_range : ∀ t : ℝ, t ∈ Set.Icc 0 ε →
      f t ∈ Metric.closedBall y ρ)
    (hF_unif : TendstoUniformlyOn F f Filter.atTop (Set.Icc 0 ε)) :
    ∀ t : ℝ, t ∈ Set.Icc 0 ε →
      Filter.Tendsto
        (fun n : ℕ => ∫ s in (0 : ℝ)..t, G (F n s))
        Filter.atTop
        (𝓝 (∫ s in (0 : ℝ)..t, G (f s))) := by
  intro t ht
  let I : Set ℝ := Set.Icc 0 ε
  have hzero_I : (0 : ℝ) ∈ I := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hsub_uIcc : Set.uIcc (0 : ℝ) t ⊆ I :=
    Set.uIcc_subset_Icc hzero_I ht
  have hG_cont : ContinuousOn G (Metric.closedBall y ρ) :=
    hG_uc.continuousOn
  have hG_unif :
      TendstoUniformlyOn
        (fun n : ℕ => fun s : ℝ => G (F n s))
        (fun s : ℝ => G (f s)) Filter.atTop I :=
    UniformContinuousOn.comp_tendstoUniformlyOn_eventually
      (s := Metric.closedBall y ρ) (t := I)
      (F := F) (f := f) (g := G)
      (Filter.Eventually.of_forall hF_range) hf_range hG_uc hF_unif
  rw [Metric.tendsto_nhds]
  intro δ hδ_pos
  let η : ℝ := (δ / 2) / (|t| + 1)
  have hden_pos : 0 < |t| + 1 := by positivity
  have hη_pos : 0 < η := div_pos (half_pos hδ_pos) hden_pos
  have hη_nonneg : 0 ≤ η := hη_pos.le
  have hη_mul_lt : η * |t - 0| < δ := by
    have habs_le : |t - 0| ≤ |t| + 1 := by
      rw [sub_zero]
      linarith [abs_nonneg t]
    have hhalf_lt : δ / 2 < δ := by linarith
    calc
      η * |t - 0| ≤ η * (|t| + 1) :=
        mul_le_mul_of_nonneg_left habs_le hη_nonneg
      _ = δ / 2 := by
        dsimp [η]
        field_simp [hden_pos.ne']
      _ < δ := hhalf_lt
  have hunif := Metric.tendstoUniformlyOn_iff.mp hG_unif η hη_pos
  filter_upwards [hunif] with n hn
  have hFn_cont : ContinuousOn (fun s : ℝ => G (F n s)) I :=
    hG_cont.comp (hF_cont n) (hF_range n)
  have hfG_cont : ContinuousOn (fun s : ℝ => G (f s)) I :=
    hG_cont.comp hf_cont hf_range
  have hFn_int : IntervalIntegrable (fun s : ℝ => G (F n s)) volume 0 t :=
    (hFn_cont.mono hsub_uIcc).intervalIntegrable
  have hf_int : IntervalIntegrable (fun s : ℝ => G (f s)) volume 0 t :=
    (hfG_cont.mono hsub_uIcc).intervalIntegrable
  have hbound :
      ∀ s : ℝ, s ∈ Set.uIoc (0 : ℝ) t →
        ‖G (F n s) - G (f s)‖ ≤ η := by
    intro s hs
    have hsI : s ∈ I := hsub_uIcc (Set.uIoc_subset_uIcc hs)
    have hdist := hn s hsI
    have hnorm : ‖G (F n s) - G (f s)‖ < η := by
      simpa [dist_eq_norm, norm_sub_rev] using hdist
    exact hnorm.le
  calc
    dist (∫ s in (0 : ℝ)..t, G (F n s))
        (∫ s in (0 : ℝ)..t, G (f s))
        = ‖(∫ s in (0 : ℝ)..t, G (F n s)) -
            (∫ s in (0 : ℝ)..t, G (f s))‖ := by
          rw [dist_eq_norm]
    _ = ‖∫ s in (0 : ℝ)..t, G (F n s) - G (f s)‖ := by
          rw [intervalIntegral.integral_sub hFn_int hf_int]
    _ ≤ η * |t - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ < δ := hη_mul_lt

/-- Ascoli limit-passage step in Peano's theorem.

Given a uniformly convergent subsequence of approximate Euler solutions and a
vanishing residual for the integral equation, the limit curve is an actual
integral solution on `[0, ε]`.  This is the compactness/limit paragraph of the
standard Peano proof, separated from the construction of the Euler polygons
themselves. -/
theorem peano_ascoli_limit_integral_solution_of_residual
    {d : ℕ} {G : E d → E d} {y : E d} {ε ρ : ℝ}
    (hε_pos : 0 < ε)
    (hG_uc : UniformContinuousOn G (Metric.closedBall y ρ))
    (γ : ℕ → ℝ → E d)
    (hcont : ∀ n : ℕ, ContinuousOn (γ n) (Set.Icc 0 ε))
    (hrange : ∀ n : ℕ, ∀ t : ℝ, t ∈ Set.Icc 0 ε →
      γ n t ∈ Metric.closedBall y ρ)
    (φ : ℕ → ℕ) (_hφ : StrictMono φ)
    (γLim : Set.Icc (0 : ℝ) ε →ᵇ E d)
    (hlim_range : ∀ t : Set.Icc (0 : ℝ) ε,
      γLim t ∈ Metric.closedBall y ρ)
    (hlim :
      Filter.Tendsto
        (fun n : ℕ =>
          peanoRestrictedCurveOnIcc (γ (φ n)) (hcont (φ n)))
        Filter.atTop (𝓝 γLim))
    (hresid : ∀ t : ℝ, t ∈ Set.Icc 0 ε →
      Filter.Tendsto
        (fun n : ℕ =>
          γ (φ n) t - (y + ∫ s in (0 : ℝ)..t, G (γ (φ n) s)))
        Filter.atTop (𝓝 0)) :
    ∃ γSol : ℝ → E d,
      γSol 0 = y ∧
      ContinuousOn γSol (Set.Icc 0 ε) ∧
      (∀ t : ℝ, ∀ ht : t ∈ Set.Icc 0 ε,
        γSol t = γLim ⟨t, ht⟩) ∧
      (∀ t : ℝ, t ∈ Set.Icc 0 ε →
        γSol t ∈ Metric.closedBall y ρ) ∧
      (∀ t : ℝ, t ∈ Set.Icc 0 ε →
        γSol t = y + ∫ s in (0 : ℝ)..t, G (γSol s)) := by
  let I : Set ℝ := Set.Icc 0 ε
  let γSol : ℝ → E d :=
    fun t => if ht : t ∈ I then γLim ⟨t, ht⟩ else y
  have hγSol_eval :
      ∀ t : ℝ, ∀ ht : t ∈ I, γSol t = γLim ⟨t, ht⟩ := by
    intro t ht
    simp [γSol, ht]
  have hγSol_cont : ContinuousOn γSol I := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun t : I => γSol t)
    have heq : (fun t : I => γSol t) = γLim := by
      funext t
      exact hγSol_eval t t.2
    simpa [heq] using γLim.continuous
  have hγSol_range :
      ∀ t : ℝ, t ∈ I → γSol t ∈ Metric.closedBall y ρ := by
    intro t ht
    rw [hγSol_eval t ht]
    exact hlim_range ⟨t, ht⟩
  have hγ_unif :
      TendstoUniformlyOn
        (fun n : ℕ => fun t : ℝ => γ (φ n) t)
        γSol Filter.atTop I := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ_pos
    have hunif :=
      BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
    have hmetric := Metric.tendstoUniformly_iff.mp hunif δ hδ_pos
    filter_upwards [hmetric] with n hn t ht
    simpa only [hγSol_eval t ht] using! hn ⟨t, ht⟩
  have hintegral_tendsto :
      ∀ t : ℝ, t ∈ I →
        Filter.Tendsto
          (fun n : ℕ => ∫ s in (0 : ℝ)..t, G (γ (φ n) s))
          Filter.atTop
          (𝓝 (∫ s in (0 : ℝ)..t, G (γSol s))) :=
    peano_integral_tendsto_of_tendstoUniformlyOn_closedBall
      hG_uc (fun n => hcont (φ n)) hγSol_cont
      (fun n => hrange (φ n)) hγSol_range hγ_unif
  have hγSol_integral :
      ∀ t : ℝ, t ∈ I →
        γSol t = y + ∫ s in (0 : ℝ)..t, G (γSol s) := by
    intro t ht
    have hpoint :
        Filter.Tendsto (fun n : ℕ => γ (φ n) t)
          Filter.atTop (𝓝 (γSol t)) := by
      have heval :
          Filter.Tendsto
            (fun n : ℕ =>
              peanoRestrictedCurveOnIcc (γ (φ n)) (hcont (φ n)) ⟨t, ht⟩)
            Filter.atTop (𝓝 (γLim ⟨t, ht⟩)) := by
        exact
          ((BoundedContinuousFunction.lipschitz_eval_const
            (α := Set.Icc (0 : ℝ) ε) (β := E d) ⟨t, ht⟩).continuous.tendsto
            γLim).comp hlim
      simpa only [hγSol_eval t ht] using! heval
    have hB_from_resid :
        Filter.Tendsto
          (fun n : ℕ => y + ∫ s in (0 : ℝ)..t, G (γ (φ n) s))
          Filter.atTop (𝓝 (γSol t)) := by
      convert hpoint.sub (hresid t ht) using 1
      · ext n
        abel_nf
      · simp
    have hB_from_integrals :
        Filter.Tendsto
          (fun n : ℕ => y + ∫ s in (0 : ℝ)..t, G (γ (φ n) s))
          Filter.atTop
          (𝓝 (y + ∫ s in (0 : ℝ)..t, G (γSol s))) :=
      (hintegral_tendsto t ht).const_add y
    exact tendsto_nhds_unique hB_from_resid hB_from_integrals
  have hzero_I : (0 : ℝ) ∈ I := ⟨le_rfl, hε_pos.le⟩
  have hγSol_zero : γSol 0 = y := by
    have h := hγSol_integral 0 hzero_I
    simpa using h
  exact
    ⟨γSol, hγSol_zero, hγSol_cont, hγSol_eval,
      hγSol_range, hγSol_integral⟩

/-- Euler residual estimate in Peano's theorem.

If approximate Euler curves satisfy the lagged integral equation, then the
difference between that lagged equation and the true integral equation tends
to zero.  The remaining construction work for Peano is to build curves
satisfying these hypotheses. -/
theorem peano_euler_polygon_residual_tendsto_zero
    {d : ℕ} {G : E d → E d} {y : E d} {ε ρ C : ℝ}
    (hε_pos : 0 < ε) (hC_nonneg : 0 ≤ C)
    (hG_uc : UniformContinuousOn G (Metric.closedBall y ρ))
    (γ : ℕ → ℝ → E d)
    (hcont : ∀ n : ℕ, ContinuousOn (γ n) (Set.Icc 0 ε))
    (hrange : ∀ n : ℕ, ∀ t : ℝ, t ∈ Set.Icc 0 ε →
      γ n t ∈ Metric.closedBall y ρ)
    (hlip : ∀ n : ℕ,
      LipschitzOnWith ⟨C, hC_nonneg⟩ (γ n) (Set.Icc 0 ε))
    (hlag_int : ∀ n : ℕ, ∀ t : ℝ, t ∈ Set.Icc 0 ε →
      IntervalIntegrable
        (fun s : ℝ => G (γ n (peanoEulerLag ε n s))) volume 0 t)
    (heuler : ∀ n : ℕ, ∀ t : ℝ, t ∈ Set.Icc 0 ε →
      γ n t =
        y + ∫ s in (0 : ℝ)..t, G (γ n (peanoEulerLag ε n s))) :
    ∀ t : ℝ, t ∈ Set.Icc 0 ε →
      Filter.Tendsto
        (fun n : ℕ =>
          γ n t - (y + ∫ s in (0 : ℝ)..t, G (γ n s)))
        Filter.atTop (𝓝 0) := by
  intro t ht
  let I : Set ℝ := Set.Icc 0 ε
  have hzero_I : (0 : ℝ) ∈ I := ⟨le_rfl, hε_pos.le⟩
  have hsub_uIcc : Set.uIcc (0 : ℝ) t ⊆ I :=
    Set.uIcc_subset_Icc hzero_I ht
  have hG_cont : ContinuousOn G (Metric.closedBall y ρ) :=
    hG_uc.continuousOn
  rw [Metric.tendsto_nhds]
  intro ζ hζ_pos
  let η : ℝ := (ζ / 2) / (|t| + 1)
  have hden_pos : 0 < |t| + 1 := by positivity
  have hη_pos : 0 < η := div_pos (half_pos hζ_pos) hden_pos
  rcases Metric.uniformContinuousOn_iff.mp hG_uc η hη_pos with
    ⟨δ, hδ_pos, hδ⟩
  have hmesh_tendsto :
      Filter.Tendsto (fun n : ℕ => C * peanoEulerStep ε n)
        Filter.atTop (𝓝 0) :=
    by simpa using (peanoEulerStep_tendsto_zero ε).const_mul C
  have hmesh_eventually :
      ∀ᶠ n : ℕ in Filter.atTop, C * peanoEulerStep ε n < δ :=
    hmesh_tendsto.eventually_lt_const hδ_pos
  have hη_mul_lt : η * |t - 0| < ζ := by
    have hη_nonneg : 0 ≤ η := hη_pos.le
    have habs_le : |t - 0| ≤ |t| + 1 := by
      rw [sub_zero]
      linarith [abs_nonneg t]
    have hhalf_lt : ζ / 2 < ζ := by linarith
    calc
      η * |t - 0| ≤ η * (|t| + 1) :=
        mul_le_mul_of_nonneg_left habs_le hη_nonneg
      _ = ζ / 2 := by
        dsimp [η]
        field_simp [hden_pos.ne']
      _ < ζ := hhalf_lt
  filter_upwards [hmesh_eventually] with n hnmesh
  have hcur_cont : ContinuousOn (fun s : ℝ => G (γ n s)) I :=
    hG_cont.comp (hcont n) (hrange n)
  have hcur_int : IntervalIntegrable (fun s : ℝ => G (γ n s)) volume 0 t :=
    (hcur_cont.mono hsub_uIcc).intervalIntegrable
  have hbound :
      ∀ s : ℝ, s ∈ Set.uIoc (0 : ℝ) t →
        ‖G (γ n (peanoEulerLag ε n s)) - G (γ n s)‖ ≤ η := by
    intro s hs
    have hsI : s ∈ I := hsub_uIcc (Set.uIoc_subset_uIcc hs)
    have hlagI : peanoEulerLag ε n s ∈ I :=
      peanoEulerLag_mem_Icc hε_pos n hsI
    have hγ_dist :
        dist (γ n (peanoEulerLag ε n s)) (γ n s) <
          δ := by
      have hlip_bound :=
        (hlip n).dist_le_mul (peanoEulerLag ε n s) hlagI s hsI
      have hstep_bound :
          dist (peanoEulerLag ε n s) s ≤ peanoEulerStep ε n := by
        rw [Real.dist_eq, abs_sub_comm]
        exact abs_sub_peanoEulerLag_le_step hε_pos n hsI.1
      have hγ_le : dist (γ n (peanoEulerLag ε n s)) (γ n s) ≤
          C * peanoEulerStep ε n := by
        calc
          dist (γ n (peanoEulerLag ε n s)) (γ n s)
              ≤ (⟨C, hC_nonneg⟩ : ℝ≥0) *
                  dist (peanoEulerLag ε n s) s := hlip_bound
          _ = C * dist (peanoEulerLag ε n s) s := by rfl
          _ ≤ C * peanoEulerStep ε n :=
              mul_le_mul_of_nonneg_left hstep_bound hC_nonneg
      exact lt_of_le_of_lt hγ_le hnmesh
    have hG_dist :
        dist (G (γ n (peanoEulerLag ε n s))) (G (γ n s)) < η :=
      hδ (γ n (peanoEulerLag ε n s)) (hrange n _ hlagI)
        (γ n s) (hrange n s hsI) hγ_dist
    have hnorm : ‖G (γ n (peanoEulerLag ε n s)) - G (γ n s)‖ < η := by
      simpa [dist_eq_norm] using hG_dist
    exact hnorm.le
  calc
    dist (γ n t - (y + ∫ s in (0 : ℝ)..t, G (γ n s))) 0
        = ‖γ n t - (y + ∫ s in (0 : ℝ)..t, G (γ n s))‖ := by
          rw [dist_eq_norm, sub_zero]
    _ = ‖(∫ s in (0 : ℝ)..t, G (γ n (peanoEulerLag ε n s))) -
          (∫ s in (0 : ℝ)..t, G (γ n s))‖ := by
          rw [heuler n t ht]
          abel_nf
    _ = ‖∫ s in (0 : ℝ)..t,
          G (γ n (peanoEulerLag ε n s)) - G (γ n s)‖ := by
          rw [intervalIntegral.integral_sub (hlag_int n t ht) hcur_int]
    _ ≤ η * |t - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ < ζ := hη_mul_lt

/-- FTC endpoint of the Peano proof.

Once the Euler-polygon/Ascoli construction gives a continuous curve satisfying
the integral equation `gamma t = y + ∫_0^t G(gamma s) ds`, the usual
fundamental theorem of calculus turns it into the right-differentiable
solution required by Federer's Peano invocation. -/
theorem peano_integral_solution_hasDerivWithinAt
    {d : ℕ} {V : Set (E d)} {G : E d → E d} {y : E d}
    {ε : ℝ} {γ : ℝ → E d}
    (hG_cont : ContinuousOn G V)
    (hγ_cont : ContinuousOn γ (Set.Icc 0 ε))
    (hγ_mem : ∀ t : ℝ, t ∈ Set.Icc 0 ε → γ t ∈ V)
    (hγ_eq : ∀ t : ℝ, t ∈ Set.Icc 0 ε →
      γ t = y + ∫ s in (0 : ℝ)..t, G (γ s)) :
    ∀ t : ℝ, t ∈ Set.Ico 0 ε →
      HasDerivWithinAt γ (G (γ t)) (Set.Ici t) t := by
  intro t ht
  let g : ℝ → E d := fun s => G (γ s)
  have ht_Icc : t ∈ Set.Icc 0 ε := Set.Ico_subset_Icc_self ht
  have hg_cont_Icc : ContinuousOn g (Set.Icc 0 ε) :=
    hG_cont.comp hγ_cont hγ_mem
  have hsub_uIcc : Set.uIcc (0 : ℝ) t ⊆ Set.Icc 0 ε := by
    rw [Set.uIcc_of_le ht.1]
    exact Set.Icc_subset_Icc le_rfl ht.2.le
  have hg_int : IntervalIntegrable g volume 0 t :=
    (hg_cont_Icc.mono hsub_uIcc).intervalIntegrable
  have hIcc_mem_ge : Set.Icc (0 : ℝ) ε ∈ 𝓝[Set.Ici t] t :=
    Icc_mem_nhdsGE_of_mem ht
  have hIcc_mem_gt : Set.Icc (0 : ℝ) ε ∈ 𝓝[Set.Ioi t] t :=
    Icc_mem_nhdsGT_of_mem ht
  have hg_meas_Icc :
      StronglyMeasurableAtFilter g (𝓝[Set.Icc (0 : ℝ) ε] t) volume :=
    hg_cont_Icc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hg_meas_right :
      StronglyMeasurableAtFilter g (𝓝[Set.Ioi t] t) volume :=
    hg_meas_Icc.filter_mono (nhdsWithin_le_of_mem hIcc_mem_gt)
  have hg_contWithin_Icc :
      ContinuousWithinAt g (Set.Icc (0 : ℝ) ε) t :=
    hg_cont_Icc.continuousWithinAt ht_Icc
  have hg_cont_right :
      ContinuousWithinAt g (Set.Ioi t) t :=
    hg_contWithin_Icc.mono_of_mem_nhdsWithin hIcc_mem_gt
  have hInt_deriv :
      HasDerivWithinAt
        (fun u : ℝ => ∫ s in (0 : ℝ)..u, g s)
        (g t) (Set.Ici t) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (s := Set.Ici t) (t := Set.Ioi t)
      hg_int hg_meas_right hg_cont_right
  have hF_deriv :
      HasDerivWithinAt
        (fun u : ℝ => y + ∫ s in (0 : ℝ)..u, g s)
        (g t) (Set.Ici t) t :=
    hInt_deriv.const_add y
  have heq_eventually :
      γ =ᶠ[𝓝[Set.Ici t] t]
        (fun u : ℝ => y + ∫ s in (0 : ℝ)..u, g s) := by
    filter_upwards [hIcc_mem_ge] with u hu
    simpa [g] using hγ_eq u hu
  have heq_at :
      γ t = y + ∫ s in (0 : ℝ)..t, g s := by
    simpa [g] using hγ_eq t ht_Icc
  simpa [g] using hF_deriv.congr_of_eventuallyEq heq_eventually heq_at

/-- Chain-rule part of Federer's Peano paragraph: along a solution
`C' = G(C)` of a unit gradient field, the distance function has derivative
`1`. -/
theorem hasDerivWithinAt_delta_comp_of_unit_gradient_solution
    {d : ℕ} {V : Set (E d)} {δ : E d → ℝ} {G : E d → E d}
    {γ : ℝ → E d} {t : ℝ}
    (hγ_mem : γ t ∈ V)
    (hδ_deriv : ∀ z : E d, z ∈ V →
      HasFDerivAt δ (innerSL ℝ (G z)) z)
    (hG_norm : ∀ z : E d, z ∈ V → ‖G z‖ = 1)
    (hγ_deriv : HasDerivWithinAt γ (G (γ t)) (Set.Ici t) t) :
    HasDerivWithinAt (fun s : ℝ => δ (γ s)) 1 (Set.Ici t) t := by
  have hcomp :=
    (hδ_deriv (γ t) hγ_mem).comp_hasDerivWithinAt t hγ_deriv
  simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq, hG_norm (γ t) hγ_mem,
    one_pow] using! hcomp

/-- Deterministic calculus part of Federer's Peano paragraph: along a solution
of the unit gradient field, `δ` increases with unit speed. -/
theorem delta_comp_eq_add_of_unit_gradient_solution
    {d : ℕ} {V : Set (E d)} {δ : E d → ℝ} {G : E d → E d}
    {γ : ℝ → E d} {ε r : ℝ}
    (hδ_lip : LipschitzWith 1 δ)
    (hγ_cont : ContinuousOn γ (Set.Icc 0 ε))
    (hγ_mem : ∀ t : ℝ, t ∈ Set.Icc 0 ε → γ t ∈ V)
    (hδ_deriv : ∀ z : E d, z ∈ V →
      HasFDerivAt δ (innerSL ℝ (G z)) z)
    (hG_norm : ∀ z : E d, z ∈ V → ‖G z‖ = 1)
    (hγ_deriv : ∀ t : ℝ, t ∈ Set.Ico 0 ε →
      HasDerivWithinAt γ (G (γ t)) (Set.Ici t) t)
    (hδ0 : δ (γ 0) = r) :
    ∀ t : ℝ, t ∈ Set.Icc 0 ε → δ (γ t) = r + t := by
  have hf_cont : ContinuousOn (fun t : ℝ => δ (γ t)) (Set.Icc 0 ε) :=
    hδ_lip.continuous.continuousOn.comp hγ_cont hγ_mem
  have hg_cont : ContinuousOn (fun t : ℝ => r + t) (Set.Icc 0 ε) := by
    fun_prop
  have hf_deriv :
      ∀ t : ℝ, t ∈ Set.Ico 0 ε →
        HasDerivWithinAt (fun s : ℝ => δ (γ s)) 1 (Set.Ici t) t := by
    intro t ht
    exact hasDerivWithinAt_delta_comp_of_unit_gradient_solution
      (hγ_mem t (Set.Ico_subset_Icc_self ht))
      hδ_deriv hG_norm (hγ_deriv t ht)
  have hg_deriv :
      ∀ t : ℝ, t ∈ Set.Ico 0 ε →
        HasDerivWithinAt (fun s : ℝ => r + s) 1 (Set.Ici t) t := by
    intro t _ht
    simpa using!
      ((hasDerivAt_const t r).add (hasDerivAt_id t)).hasDerivWithinAt
  have hinit : δ (γ 0) = r + 0 := by simpa using hδ0
  exact eq_of_has_deriv_right_eq hf_deriv hg_deriv hf_cont hg_cont hinit

/-- Pairwise version of the equality case in Federer's Peano paragraph:
every subsegment of the Peano curve realizes distance equal to elapsed time. -/
theorem dist_solution_eq_sub_of_unit_gradient_solution
    {d : ℕ} {V : Set (E d)} {δ : E d → ℝ} {G : E d → E d}
    {γ : ℝ → E d} {ε r a b : ℝ}
    (hδ_lip : LipschitzWith 1 δ)
    (hγ_cont : ContinuousOn γ (Set.Icc 0 ε))
    (hγ_mem : ∀ t : ℝ, t ∈ Set.Icc 0 ε → γ t ∈ V)
    (hδ_deriv : ∀ z : E d, z ∈ V →
      HasFDerivAt δ (innerSL ℝ (G z)) z)
    (hG_norm : ∀ z : E d, z ∈ V → ‖G z‖ = 1)
    (hγ_deriv : ∀ t : ℝ, t ∈ Set.Ico 0 ε →
      HasDerivWithinAt γ (G (γ t)) (Set.Ici t) t)
    (hδ0 : δ (γ 0) = r)
    (ha : a ∈ Set.Icc 0 ε) (hb : b ∈ Set.Icc 0 ε) (hab : a ≤ b) :
    dist (γ b) (γ a) = b - a := by
  have hδ_eq :
      ∀ s : ℝ, s ∈ Set.Icc 0 ε → δ (γ s) = r + s :=
    delta_comp_eq_add_of_unit_gradient_solution
      hδ_lip hγ_cont hγ_mem hδ_deriv hG_norm hγ_deriv hδ0
  have hsub_Icc : Set.Icc a b ⊆ Set.Icc 0 ε := by
    intro x hx
    exact ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
  have hsub_Ico : Set.Ico a b ⊆ Set.Ico 0 ε := by
    intro x hx
    exact ⟨le_trans ha.1 hx.1, lt_of_lt_of_le hx.2 hb.2⟩
  have hγ_cont_ab : ContinuousOn γ (Set.Icc a b) :=
    hγ_cont.mono hsub_Icc
  have hγ_deriv_ab :
      ∀ x : ℝ, x ∈ Set.Ico a b →
        HasDerivWithinAt γ (G (γ x)) (Set.Ici x) x := by
    intro x hx
    exact hγ_deriv x (hsub_Ico hx)
  have hbound :
      ∀ x : ℝ, x ∈ Set.Ico a b → ‖G (γ x)‖ ≤ (1 : ℝ) := by
    intro x hx
    rw [hG_norm (γ x) (hγ_mem x (hsub_Icc (Set.Ico_subset_Icc_self hx)))]
  have hdist_upper : dist (γ b) (γ a) ≤ b - a := by
    have hnorm :=
      norm_image_sub_le_of_norm_deriv_right_le_segment
        hγ_cont_ab hγ_deriv_ab hbound b (by exact ⟨hab, le_rfl⟩)
    simpa [dist_eq_norm] using hnorm
  have hδ_dist : dist (δ (γ b)) (δ (γ a)) = b - a := by
    rw [dist_eq_norm, hδ_eq b hb, hδ_eq a ha]
    have hba_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab
    simp [abs_of_nonneg hba_nonneg]
  have hdist_lower : b - a ≤ dist (γ b) (γ a) := by
    have hlip := hδ_lip.dist_le_mul (γ b) (γ a)
    simpa [hδ_dist] using hlip
  exact le_antisymm hdist_upper hdist_lower

/-- Equality case in Federer's Peano paragraph: if every subsegment of a
right-differentiable curve realizes distance equal to elapsed time, then the
curve is the straight ray in its initial right-derivative direction.

This is the deterministic part of the line in Federer's proof of 4.8(6)
saying that equality in the length-distance estimate makes the Peano solution
parameterize a straight segment.  The proof uses the standard strict-convex
betweenness theorem: equality in the triangle inequality puts intermediate
points on the affine line. -/
theorem straight_of_pairwise_dist_eq_sub_of_hasDerivWithinAt
    {d : ℕ} {γ : ℝ → E d} {ε : ℝ} {v : E d}
    (hε_pos : 0 < ε)
    (hγ_deriv0 : HasDerivWithinAt γ v (Set.Ici 0) 0)
    (hdist : ∀ a b : ℝ, a ∈ Set.Icc 0 ε → b ∈ Set.Icc 0 ε → a ≤ b →
      dist (γ b) (γ a) = b - a) :
    ∀ t : ℝ, t ∈ Set.Icc 0 ε → γ t = γ 0 + t • v := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hdist0t_rev : dist (γ t) (γ 0) = t := by
    simpa using
      hdist 0 t ⟨le_rfl, hε_pos.le⟩ ht ht.1
  have hdist0t : dist (γ 0) (γ t) = t := by
    simpa [dist_comm] using hdist0t_rev
  have hslope_tendsto :
      Filter.Tendsto (slope γ 0) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
    have h :=
      (hasDerivWithinAt_iff_tendsto_slope'
        (f := γ) (f' := v) (s := Set.Ioi (0 : ℝ)) (x := 0)
        (by simp)).1 hγ_deriv0.Ioi_of_Ici
    simpa using h
  have hslope_eventually :
      ∀ᶠ s in 𝓝[>] (0 : ℝ),
        slope γ 0 s = t⁻¹ • (γ t - γ 0) := by
    filter_upwards
      [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds ht_pos),
        nhdsWithin_le_nhds (Iio_mem_nhds hε_pos)]
      with s hs_pos hst hsε
    have hs_pos' : 0 < s := hs_pos
    have hs_ne : s ≠ 0 := hs_pos'.ne'
    have hsIcc : s ∈ Set.Icc 0 ε := ⟨hs_pos'.le, hsε.le⟩
    have hs_le_t : s ≤ t := hst.le
    have hdist0s_rev : dist (γ s) (γ 0) = s := by
      simpa using
        hdist 0 s ⟨le_rfl, hε_pos.le⟩ hsIcc hsIcc.1
    have hdist0s : dist (γ 0) (γ s) = s := by
      simpa [dist_comm] using hdist0s_rev
    have hdistst_rev : dist (γ t) (γ s) = t - s := by
      simpa using hdist s t hsIcc ht hs_le_t
    have hdistst : dist (γ s) (γ t) = t - s := by
      simpa [dist_comm] using hdistst_rev
    have hline :
        γ s = AffineMap.lineMap (γ 0) (γ t) (s / t) := by
      refine
        eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
          (x := γ 0) (y := γ s) (z := γ t) (r := s / t) ?_ ?_
      · rw [hdist0s, hdist0t]
        field_simp [ht_ne]
      · rw [hdistst, hdist0t]
        field_simp [ht_ne]
    have hsub : γ s - γ 0 = (s / t) • (γ t - γ 0) := by
      calc
        γ s - γ 0
            = AffineMap.lineMap (γ 0) (γ t) (s / t) - γ 0 := by rw [hline]
        _ = (s / t) • (γ t - γ 0) := by
          rw [AffineMap.lineMap_apply_module']
          abel
    rw [slope_def_module, sub_zero, hsub, smul_smul]
    have hcoef : s⁻¹ * (s / t) = t⁻¹ := by
      field_simp [hs_ne, ht_ne]
    rw [hcoef]
  have hconst_tendsto :
      Filter.Tendsto (fun _s : ℝ => t⁻¹ • (γ t - γ 0))
        (𝓝[>] (0 : ℝ)) (𝓝 (t⁻¹ • (γ t - γ 0))) :=
    tendsto_const_nhds
  have hv_eq :
      v = t⁻¹ • (γ t - γ 0) := by
    exact tendsto_nhds_unique
      (hslope_tendsto.congr' hslope_eventually)
      hconst_tendsto
  have htv : t • v = γ t - γ 0 := by
    rw [hv_eq, smul_smul]
    field_simp [ht_ne]
    simp
  calc
    γ t = γ 0 + (γ t - γ 0) := by abel
    _ = γ 0 + t • v := by rw [htv]

/-- Peano's local existence theorem for autonomous continuous vector fields
on open subsets of finite-dimensional Euclidean space.

This is the standard ODE theorem invoked in Federer's proof of 4.8(6).  The
solution is stated only on a right interval because this is the part used in
the no-focal ray-extension argument. -/
theorem peano_local_solution_of_continuous_vector_field
    {d : ℕ} {V : Set (E d)} {G : E d → E d} {y : E d}
    (hV_open : IsOpen V)
    (hyV : y ∈ V)
    (hG_cont : ContinuousOn G V) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → E d,
      γ 0 = y ∧
      ContinuousOn γ (Set.Icc 0 ε) ∧
      (∀ t : ℝ, t ∈ Set.Icc 0 ε → γ t ∈ V) ∧
      (∀ t : ℝ, t ∈ Set.Ico 0 ε →
        HasDerivWithinAt γ (G (γ t)) (Set.Ici t) t) := by
  rcases peano_compact_closedBall_bound hV_open hyV hG_cont with
    ⟨ρ, C, hρ_pos, hC_nonneg, hball_subset, hG_bound⟩
  rcases peano_time_radius_of_bound hρ_pos hC_nonneg with
    ⟨ε, hε_pos, _hε_le_one, hmove⟩
  let γ : ℕ → ℝ → E d :=
    fun n => peanoEulerPolygon G y ε n
  have hG_uc : UniformContinuousOn G (Metric.closedBall y ρ) :=
    peano_uniformContinuousOn_closedBall hball_subset hG_cont
  have hcont : ∀ n : ℕ, ContinuousOn (γ n) (Set.Icc 0 ε) := by
    intro n
    exact peanoEulerPolygon_continuousOn hε_pos
  have hrange :
      ∀ n : ℕ, ∀ t : ℝ, t ∈ Set.Icc 0 ε →
        γ n t ∈ Metric.closedBall y ρ := by
    intro n t ht
    exact
      peanoEulerPolygon_mem_closedBall
        hε_pos hC_nonneg hG_bound hmove ht
  have hlip :
      ∀ n : ℕ,
        LipschitzOnWith ⟨C, hC_nonneg⟩ (γ n) (Set.Icc 0 ε) := by
    intro n
    exact
      peanoEulerPolygon_lipschitzOnWith
        hε_pos hC_nonneg hG_bound hmove
  rcases peano_ascoli_subseq_of_lipschitz_closedBall
      hC_nonneg γ hcont hrange hlip with
    ⟨φ, hφ_mono, γLim, hlim_range, hlim⟩
  have hlag_int :
      ∀ n : ℕ, ∀ t : ℝ, t ∈ Set.Icc 0 ε →
        IntervalIntegrable
          (fun s : ℝ => G (γ n (peanoEulerLag ε n s))) volume 0 t := by
    intro n t ht
    exact
      peanoEulerLaggedIntegrand_intervalIntegrable
        hε_pos hC_nonneg hG_bound hmove ht
  have heuler :
      ∀ n : ℕ, ∀ t : ℝ, t ∈ Set.Icc 0 ε →
        γ n t =
          y + ∫ s in (0 : ℝ)..t,
            G (γ n (peanoEulerLag ε n s)) := by
    intro n t ht
    exact
      peanoEulerPolygon_laggedIntegralEquation
        hε_pos hC_nonneg hG_bound hmove ht
  have hresid_all :
      ∀ t : ℝ, t ∈ Set.Icc 0 ε →
        Filter.Tendsto
          (fun n : ℕ =>
            γ n t - (y + ∫ s in (0 : ℝ)..t, G (γ n s)))
          Filter.atTop (𝓝 0) :=
    peano_euler_polygon_residual_tendsto_zero
      hε_pos hC_nonneg hG_uc γ hcont hrange hlip hlag_int heuler
  have hresid :
      ∀ t : ℝ, t ∈ Set.Icc 0 ε →
        Filter.Tendsto
          (fun n : ℕ =>
            γ (φ n) t - (y + ∫ s in (0 : ℝ)..t, G (γ (φ n) s)))
          Filter.atTop (𝓝 0) := by
    intro t ht
    exact (hresid_all t ht).comp hφ_mono.tendsto_atTop
  rcases peano_ascoli_limit_integral_solution_of_residual
      hε_pos hG_uc γ hcont hrange φ hφ_mono γLim
      hlim_range hlim hresid with
    ⟨γSol, hγSol_zero, hγSol_cont, _hγSol_eval,
      hγSol_range, hγSol_integral⟩
  have hγSol_memV :
      ∀ t : ℝ, t ∈ Set.Icc 0 ε → γSol t ∈ V := by
    intro t ht
    exact hball_subset (hγSol_range t ht)
  have hγSol_deriv :
      ∀ t : ℝ, t ∈ Set.Ico 0 ε →
        HasDerivWithinAt γSol (G (γSol t)) (Set.Ici t) t :=
    peano_integral_solution_hasDerivWithinAt
      hG_cont hγSol_cont hγSol_memV hγSol_integral
  exact
    ⟨ε, hε_pos, γSol, hγSol_zero, hγSol_cont,
      hγSol_memV, hγSol_deriv⟩

/-- Peano/unit-gradient-flow continuation used in Federer's proof of 4.8(6).

This is the non-geometric analysis theorem Federer invokes after proving
4.8(5): for a continuous unit vector field `G` on an open set, if `δ` is
1-Lipschitz and has derivative `inner (G z)` at each point, then the Peano
solution of `C' = G(C)` through `y` is a straight unit-speed segment in the
initial direction as long as it remains local.  Consequently `δ` grows with
unit slope along that segment.

The standard proof is exactly Federer's paragraph: Peano gives `C`; the
identities `‖C'‖ = 1` and `(δ ∘ C)' = 1`, together with the 1-Lipschitz bound
for `δ`, force equality in the length-distance inequalities, hence the curve
is the straight segment in direction `G y`. -/
theorem peano_unit_gradient_flow_ray_distance_extension
    {d : ℕ} {V : Set (E d)} {δ : E d → ℝ} {G : E d → E d}
    {y v : E d} {r : ℝ}
    (hV_open : IsOpen V)
    (hyV : y ∈ V)
    (hδ_lip : LipschitzWith 1 δ)
    (hG_cont : ContinuousOn G V)
    (hδ_deriv : ∀ z : E d, z ∈ V →
      HasFDerivAt δ (innerSL ℝ (G z)) z)
    (hG_norm : ∀ z : E d, z ∈ V → ‖G z‖ = 1)
    (hδy : δ y = r)
    (hGy : G y = v) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ s : ℝ, 0 ≤ s → s < ε → δ (y + s • v) = r + s := by
  rcases peano_local_solution_of_continuous_vector_field
      hV_open hyV hG_cont with
    ⟨ε, hε_pos, γ, hγ0, hγ_cont, hγ_mem, hγ_deriv⟩
  refine ⟨ε, hε_pos, ?_⟩
  have hδ_eq :
      ∀ t : ℝ, t ∈ Set.Icc 0 ε → δ (γ t) = r + t :=
    delta_comp_eq_add_of_unit_gradient_solution
      hδ_lip hγ_cont hγ_mem hδ_deriv hG_norm hγ_deriv
      (by simpa [hγ0] using hδy)
  have hdist :
      ∀ a b : ℝ, a ∈ Set.Icc 0 ε → b ∈ Set.Icc 0 ε → a ≤ b →
        dist (γ b) (γ a) = b - a := by
    intro a b ha hb hab
    exact
      dist_solution_eq_sub_of_unit_gradient_solution
        hδ_lip hγ_cont hγ_mem hδ_deriv hG_norm hγ_deriv
        (by simpa [hγ0] using hδy) ha hb hab
  have hγ_deriv0 :
      HasDerivWithinAt γ v (Set.Ici 0) 0 := by
    have h0Ico : (0 : ℝ) ∈ Set.Ico 0 ε := ⟨le_rfl, hε_pos⟩
    simpa [hγ0, hGy] using hγ_deriv 0 h0Ico
  have hstraight :
      ∀ t : ℝ, t ∈ Set.Icc 0 ε → γ t = γ 0 + t • v :=
    straight_of_pairwise_dist_eq_sub_of_hasDerivWithinAt
      hε_pos hγ_deriv0 hdist
  intro s hs_nonneg hs_lt
  have hsIcc : s ∈ Set.Icc 0 ε := ⟨hs_nonneg, le_of_lt hs_lt⟩
  have hγs : γ s = y + s • v := by
    simpa [hγ0] using hstraight s hsIcc
  rw [← hγs]
  exact hδ_eq s hsIcc

/-- Federer 4.8(5)-to-4.8(6), local Peano/no-focal extension.

This is the standard hard local source: on the interior of the unique
projection domain, the distance is `C^1`; Peano's theorem applied to its unit
gradient shows that a projected unit normal ray extends a little farther while
keeping the same projection. -/
theorem normalRay_metricProjection_local_extension_of_interior_unp
    {d : ℕ} {S : Set (E d)} {p u : E d} {r : ℝ}
    (hclosed : IsClosed S)
    (hu_norm : ‖u‖ = 1)
    (hr_pos : 0 < r)
    (hr_unp : p + r • u ∈ interior (UniqueProjectionDomain S))
    (hr_proj : IsMetricProjection S (p + r • u) p) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ s : ℝ, r ≤ s → s < r + ε →
        IsMetricProjection S (p + s • u) p := by
  let x : E d := p + r • u
  let V : Set (E d) := interior (UniqueProjectionDomain S) \ S
  have hx_unp : x ∈ UniqueProjectionDomain S := interior_subset hr_unp
  have hx_not_mem : x ∉ S := by
    simpa [x] using
      normalRay_point_not_mem_of_pos_metricProjection
        hu_norm hr_pos hr_proj
  have hxV : x ∈ V := ⟨by simpa [x] using hr_unp, hx_not_mem⟩
  have hV_open : IsOpen V := isOpen_interior.sdiff hclosed
  have hπ : uniqueProjectionPoint S x = p :=
    uniqueProjectionPoint_eq_of_metricProjection hx_unp (by simpa [x] using hr_proj)
  have hδx : Metric.infDist x S = r := by
    simpa [x] using
      infDist_normalRay_eq_radius_of_metricProjection
        hu_norm hr_pos.le hr_proj
  have hx_sub : x - uniqueProjectionPoint S x = r • u := by
    simp [x, hπ]
  have hGx : federerDistanceGradient S x = u := by
    rw [federerDistanceGradient, hδx, hx_sub, smul_smul]
    have hcoef : r⁻¹ * r = 1 := inv_mul_cancel₀ hr_pos.ne'
    rw [hcoef, one_smul]
  have hG_cont :
      ContinuousOn (federerDistanceGradient S) V :=
    federerDistanceGradient_continuousOn (S := S) hclosed
  have hδ_deriv :
      ∀ z : E d, z ∈ V →
        HasFDerivAt (fun y : E d => Metric.infDist y S)
          (innerSL ℝ (federerDistanceGradient S z)) z := by
    intro z hz
    exact hasFDerivAt_infDist_uniqueProjectionDomain_gradient
      (S := S) hclosed hz.1 hz.2
  have hG_norm :
      ∀ z : E d, z ∈ V → ‖federerDistanceGradient S z‖ = 1 := by
    intro z hz
    exact norm_federerDistanceGradient_eq_one
      (S := S) (interior_subset hz.1) hz.2
  rcases
      peano_unit_gradient_flow_ray_distance_extension
        (V := V)
        (δ := fun y : E d => Metric.infDist y S)
        (G := federerDistanceGradient S)
        (y := x) (v := u) (r := r)
        hV_open hxV (Metric.lipschitz_infDist_pt S)
        hG_cont hδ_deriv hG_norm hδx hGx with
    ⟨ε, hε_pos, hε_dist⟩
  refine ⟨ε, hε_pos, ?_⟩
  intro s hrs hsε
  have hs_nonneg : 0 ≤ s := hr_pos.le.trans hrs
  have hsr_nonneg : 0 ≤ s - r := sub_nonneg.mpr hrs
  have hsr_lt : s - r < ε := by linarith
  have hline : x + (s - r) • u = p + s • u := by
    dsimp [x]
    module
  have hδline :
      Metric.infDist (p + s • u) S = s := by
    have hδ := hε_dist (s - r) hsr_nonneg hsr_lt
    rw [hline] at hδ
    have hsum : r + (s - r) = s := by ring
    simpa [hsum] using hδ
  refine ⟨hr_proj.1, ?_⟩
  rw [dist_normal_ray_base_of_unit hu_norm hs_nonneg]
  exact hδline.symm

/-- Federer 4.8(6), strict upward no-focal/ray-persistence step.  The
lower-radius case is elementary and handled separately by
`normalRay_metricProjection_of_le_radius`; this theorem is the actual hard
Peano/distance-differentiability no-focal assertion. -/
theorem HasLocalReachAtLeast.noFocal_ray_persistence_of_lt_initial_radius
    {d : ℕ} {S : Set (E d)} {τ σ : ℝ} {p u : E d}
    (hlocal : HasLocalReachAtLeast S p τ)
    (hclosed : IsClosed S)
    (hu_norm : ‖u‖ = 1)
    (hσ_pos : 0 < σ) (_hστ : σ < τ)
    (hσ_proj : IsMetricProjection S (p + σ • u) p) :
    ∀ {ρ : ℝ}, σ < ρ → ρ < τ →
      IsMetricProjection S (p + ρ • u) p := by
  intro ρ hσρ_lt hρτ
  have hσρ : σ ≤ ρ := hσρ_lt.le
  refine rightContinuationOn_Icc
    (P := fun t : ℝ => IsMetricProjection S (p + t • u) p)
    hσρ hσ_proj ?_ ?_
  · have hclosed_ray :
        IsClosed {t : ℝ | IsMetricProjection S (p + t • u) p} :=
      isClosed_setOf_normalRay_metricProjection (S := S) (p := p) (u := u)
    simpa [Set.inter_def, and_left_comm, and_assoc] using
      (isClosed_Icc.inter hclosed_ray :
        IsClosed (Set.Icc σ ρ ∩
          {t : ℝ | IsMetricProjection S (p + t • u) p}))
  · intro t htIcc htρ ht_proj
    have ht_nonneg : 0 ≤ t := hσ_pos.le.trans htIcc.1
    have ht_pos : 0 < t := lt_of_lt_of_le hσ_pos htIcc.1
    have htτ : t < τ := lt_of_le_of_lt htIcc.2 hρτ
    have hdist_tp : dist (p + t • u) p = t :=
      dist_normal_ray_base_of_unit hu_norm ht_nonneg
    have ht_unp : p + t • u ∈ interior (UniqueProjectionDomain S) :=
      hlocal.ball_subset_interior_uniqueProjectionDomain
        (by simpa [Metric.mem_ball, hdist_tp] using htτ)
    rcases
        normalRay_metricProjection_local_extension_of_interior_unp
          hclosed hu_norm ht_pos ht_unp ht_proj with
      ⟨ε, hε_pos, hε_ext⟩
    refine ⟨ε, hε_pos, ?_⟩
    intro s hts hs_min
    exact hε_ext s hts
      (lt_of_lt_of_le hs_min (min_le_right ρ (t + ε)))

/-- Federer 4.8(6), no-focal/ray-persistence form.  Along a unit direction
whose ray already projects to `p` at one positive radius below local reach,
every smaller-than-reach point on the same ray still has `p` as its unique
nearest point. -/
theorem HasLocalReachAtLeast.noFocal_ray_persistence
    {d : ℕ} {S : Set (E d)} {τ σ : ℝ} {p u : E d}
    (hlocal : HasLocalReachAtLeast S p τ)
    (hclosed : IsClosed S)
    (hu_norm : ‖u‖ = 1)
    (hσ_pos : 0 < σ) (hστ : σ < τ)
    (hσ_proj : IsMetricProjection S (p + σ • u) p) :
    ∀ {ρ : ℝ}, 0 < ρ → ρ < τ →
      IsUniqueMetricProjection S (p + ρ • u) p := by
  intro ρ hρ_pos hρτ
  have hmetric : IsMetricProjection S (p + ρ • u) p := by
    by_cases hρσ : ρ ≤ σ
    · exact
        normalRay_metricProjection_of_le_radius
          hu_norm hρ_pos.le hρσ hσ_proj
    · exact
        hlocal.noFocal_ray_persistence_of_lt_initial_radius
          hclosed hu_norm hσ_pos hστ hσ_proj
          (lt_of_not_ge hρσ) hρτ
  have hdist_lt : dist (p + ρ • u) p < τ := by
    rw [dist_normal_ray_base_of_unit hu_norm hρ_pos.le]
    exact hρτ
  exact hlocal.uniqueMetricProjection_of_metricProjection hdist_lt hmetric

/-- Moving-base form of Federer 4.8(6).  If `q ∈ S` is close enough to the
base point of a local reach ball, then a normal ray based at `q` can be
continued up to any radius `ρ` satisfying `dist q p + ρ < τ`.

This is the exact localization needed in Federer's proof of 4.8(11), where
the base point is the moving projection `ξ_A(p+t u)`. -/
theorem HasLocalReachAtLeast.noFocal_moving_base_extension_of_dist_add_lt
    {d : ℕ} {S : Set (E d)} {τ σ ρ : ℝ} {p q u : E d}
    (hlocal : HasLocalReachAtLeast S p τ)
    (hclosed : IsClosed S)
    (hqS : q ∈ S)
    (hu_norm : ‖u‖ = 1)
    (hσ_pos : 0 < σ) (hσρ : σ ≤ ρ)
    (hdist_add : dist q p + ρ < τ)
    (hσ_proj : IsMetricProjection S (q + σ • u) q) :
    IsMetricProjection S (q + ρ • u) q := by
  let θ : ℝ := (ρ + (τ - dist q p)) / 2
  have hρ_ltθ : ρ < θ := by
    dsimp [θ]
    linarith
  have hdistθ : dist q p + θ < τ := by
    dsimp [θ]
    linarith
  have hθ_pos : 0 < θ := lt_of_lt_of_le hσ_pos (hσρ.trans hρ_ltθ.le)
  have hlocal_q : HasLocalReachAtLeast S q θ :=
    hlocal.of_mem_of_dist_add_lt hqS hθ_pos hdistθ
  have hσθ : σ < θ := lt_of_le_of_lt hσρ hρ_ltθ
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hσ_pos hσρ
  exact
    (hlocal_q.noFocal_ray_persistence
      hclosed hu_norm hσ_pos hσθ hσ_proj hρ_pos hρ_ltθ).1

/-- Federer's moving-base construction from the proof of 4.8(11): from a
unique projection point `z`, the normalized distance-gradient ray based at
`ξ_S(z)` can be extended by an additional amount `r`, provided that the
resulting radius remains inside the original local reach ball. -/
theorem uniqueProjectionPoint_gradient_extension_metricProjection
    {d : ℕ} {S : Set (E d)} {τ r : ℝ} {p z : E d}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hr_nonneg : 0 ≤ r)
    (hz_unp : z ∈ UniqueProjectionDomain S)
    (hz_not_mem : z ∉ S)
    (hdist_add :
      dist (uniqueProjectionPoint S z) p + (Metric.infDist z S + r) < τ) :
    IsMetricProjection S
      (z + r • federerDistanceGradient S z)
      (uniqueProjectionPoint S z) := by
  let q : E d := uniqueProjectionPoint S z
  let δ : ℝ := Metric.infDist z S
  let g : E d := federerDistanceGradient S z
  have hqS : q ∈ S := by
    simpa [q] using uniqueProjectionPoint_mem (S := S) hz_unp
  have hδ_pos : 0 < δ := by
    simpa [δ] using
      infDist_pos_of_uniqueProjectionDomain_not_mem
        (S := S) hclosed hz_unp hz_not_mem
  have hg_norm : ‖g‖ = 1 := by
    simpa [g] using
      norm_federerDistanceGradient_eq_one
        (S := S) hz_unp hz_not_mem
  have hbase : q + δ • g = z := by
    dsimp [q, δ, g]
    rw [federerDistanceGradient, smul_smul]
    have hcoef : Metric.infDist z S * (Metric.infDist z S)⁻¹ = 1 :=
      mul_inv_cancel₀ hδ_pos.ne'
    rw [hcoef, one_smul]
    abel
  have hσ_proj : IsMetricProjection S (q + δ • g) q := by
    simpa [q, hbase] using uniqueProjectionPoint_spec (S := S) hz_unp
  have hδ_le : δ ≤ δ + r := by linarith
  have hmetric :
      IsMetricProjection S (q + (δ + r) • g) q :=
    hlocal.noFocal_moving_base_extension_of_dist_add_lt
      hclosed hqS hg_norm hδ_pos hδ_le
      (by simpa [q, δ] using hdist_add)
      hσ_proj
  have hendpoint : q + (δ + r) • g = z + r • g := by
    rw [add_smul]
    rw [← add_assoc, hbase]
  simpa [q, g, hendpoint] using hmetric

/-- Federer 4.8(6), metric-projection part: a nonzero projection vector inside
a local reach ball can be extended along its ray to any larger radius still
below local reach.  This is the genuine no-focal positive-reach input; the norm
of the normalized vector is handled separately by
`norm_radial_extension_to_radius`. -/
theorem metricProjection_radial_extension_to_radius_metricProjection
    {d : ℕ} {S : Set (E d)} {τ r : ℝ} {p z : E d}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hr_pos : 0 < r) (hrτ : r < τ)
    (hz_ne : z ≠ 0) (hz_norm_le : ‖z‖ ≤ r)
    (hz_proj : IsMetricProjection S (p + z) p) :
    IsMetricProjection S (p + (r / ‖z‖) • z) p := by
  let u : E d := (‖z‖)⁻¹ • z
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_norm_pos)]
    exact inv_mul_cancel₀ hz_norm_pos.ne'
  have hz_as_ray : ‖z‖ • u = z := by
    dsimp [u]
    rw [smul_smul]
    rw [mul_inv_cancel₀ hz_norm_pos.ne', one_smul]
  have hz_norm_lt : ‖z‖ < τ := lt_of_le_of_lt hz_norm_le hrτ
  have hσ_proj : IsMetricProjection S (p + ‖z‖ • u) p := by
    simpa [hz_as_ray] using hz_proj
  have huniq :
      IsUniqueMetricProjection S (p + r • u) p :=
    hlocal.noFocal_ray_persistence
      hclosed hu_norm hz_norm_pos hz_norm_lt hσ_proj hr_pos hrτ
  simpa [u, smul_smul, div_eq_mul_inv] using huniq.1

/-- Federer 4.8(6), radial extension/no-focal form: a nonzero projection vector
inside a local reach ball can be extended along its ray to any larger radius
still below local reach. -/
theorem metricProjection_radial_extension_to_radius
    {d : ℕ} {S : Set (E d)} {τ r : ℝ} {p z : E d}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hr_pos : 0 < r) (hrτ : r < τ)
    (hz_ne : z ≠ 0) (hz_norm_le : ‖z‖ ≤ r)
    (hz_proj : IsMetricProjection S (p + z) p) :
    ProjectedNormalVectorAtRadius S p r ((r / ‖z‖) • z) := by
  exact ⟨
    norm_radial_extension_to_radius hr_pos hz_ne,
    metricProjection_radial_extension_to_radius_metricProjection
      hclosed hlocal hr_pos hrτ hz_ne hz_norm_le hz_proj⟩

/-- Federer 4.8(2) and 4.8(6), structural additivity part: the projected
radius cone is closed under addition. -/
theorem projectedNormalConeAtRadius_add_mem
    {d : ℕ} {S : Set (E d)} {τ r : ℝ} {p x y : E d}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hr_pos : 0 < r) (hrτ : r < τ)
    (hx : x ∈ ProjectedNormalConeAtRadius S p r)
    (hy : y ∈ ProjectedNormalConeAtRadius S p r) :
    x + y ∈ ProjectedNormalConeAtRadius S p r := by
  rcases hx with rfl | ⟨a, v, ha_pos, hv_projected, rfl⟩
  · simpa using hy
  rcases hy with rfl | ⟨b, w, hb_pos, hw_projected, rfl⟩
  · rw [add_zero]
    exact Or.inr ⟨a, v, ha_pos, hv_projected, rfl⟩
  by_cases hsum_zero : a • v + b • w = 0
  · exact Or.inl hsum_zero
  · let c : ℝ := a + b
    have hc_pos : 0 < c := by
      dsimp [c]
      positivity
    let α : ℝ := a / c
    let β : ℝ := b / c
    let z : E d := α • v + β • w
    have hα_nonneg : 0 ≤ α := by
      dsimp [α]
      positivity
    have hβ_nonneg : 0 ≤ β := by
      dsimp [β]
      positivity
    have hαβ : α + β = 1 := by
      dsimp [α, β, c]
      field_simp [hc_pos.ne']
    have hz_proj : IsMetricProjection S (p + z) p :=
      metricProjectionVector_convex_combo
        hα_nonneg hβ_nonneg hαβ hv_projected.2 hw_projected.2
    have hz_norm_le : ‖z‖ ≤ r := by
      have hnorm_le : ‖z‖ ≤ ‖α • v‖ + ‖β • w‖ := by
        dsimp [z]
        exact norm_add_le (α • v) (β • w)
      have hnorm_rhs : ‖α • v‖ + ‖β • w‖ = r := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hα_nonneg, abs_of_nonneg hβ_nonneg,
          hv_projected.1, hw_projected.1]
        rw [← add_mul, hαβ, one_mul]
      exact hnorm_le.trans_eq hnorm_rhs
    have hsum_eq : a • v + b • w = c • z := by
      dsimp [z, α, β, c]
      rw [smul_add, smul_smul, smul_smul]
      have ha_scale : (a + b) * (a / (a + b)) = a := by
        field_simp [hc_pos.ne']
      have hb_scale : (a + b) * (b / (a + b)) = b := by
        field_simp [hc_pos.ne']
      rw [ha_scale, hb_scale]
    have hz_ne : z ≠ 0 := by
      intro hz_zero
      apply hsum_zero
      rw [hsum_eq, hz_zero, smul_zero]
    have hradial :
        (r / ‖z‖) • z ∈ RadiusProjectionVectorSet S p r :=
      metricProjection_radial_extension_to_radius
        hclosed hlocal hr_pos hrτ hz_ne hz_norm_le hz_proj
    have hradial_sum :
        (r / ‖a • v + b • w‖) • (a • v + b • w) ∈
          RadiusProjectionVectorSet S p r := by
      rw [hsum_eq]
      simpa [z] using
        (show (r / ‖c • z‖) • (c • z) ∈
            RadiusProjectionVectorSet S p r from by
          rw [radial_normalization_pos_smul hc_pos hz_ne]
          exact hradial)
    exact
      projectedNormalConeAtRadius_mem_of_radial_mem_radiusProjectionVectorSet
        hr_pos hsum_zero hradial_sum

/-- Federer 4.8(12), structural part: the projected radius cone is a closed
convex cone.  The zero and scalar-closure pieces are definitional; closedness
and additivity are the geometric parts above. -/
theorem projectedNormalConeAtRadius_isClosedConvexCone
    {d : ℕ} {S : Set (E d)} {τ r : ℝ} {p : E d}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hr_pos : 0 < r) (hrτ : r < τ) :
    IsClosedConvexCone (ProjectedNormalConeAtRadius S p r) := by
  refine ⟨
    projectedNormalConeAtRadius_isClosed hr_pos,
    projectedNormalConeAtRadius_zero_mem,
    ?_,
    ?_⟩
  · intro a ha x hx
    exact projectedNormalConeAtRadius_smul_mem ha hx
  · intro x hx y hy
    exact projectedNormalConeAtRadius_add_mem hclosed hlocal hr_pos hrτ hx hy

/-- Failure of the distance-quotient condition gives a positive linear lower
bound for the distance along all sufficiently small positive points on the
ray. -/
theorem exists_lower_bound_of_not_distanceQuotientZeroAt
    {d : ℕ} {S : Set (E d)} {p u : E d}
    (hnot : ¬ DistanceQuotientZeroAt S p u) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ t : ℝ, 0 < t → t < ε →
        ε * t ≤ Metric.infDist (p + t • u) S := by
  dsimp [DistanceQuotientZeroAt] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε_pos, hε⟩
  refine ⟨ε, hε_pos, ?_⟩
  intro t ht_pos ht_lt
  exact hε t ht_pos ht_lt

/-- A smaller version of `exists_lower_bound_of_not_distanceQuotientZeroAt`,
with the lower-bound constant also constrained by a prescribed positive
radius.  This is the quantitative choice of Federer's small `ε` in the proof
of 4.8(11). -/
theorem exists_small_lower_bound_of_not_distanceQuotientZeroAt
    {d : ℕ} {S : Set (E d)} {p u : E d} {R : ℝ}
    (hnot : ¬ DistanceQuotientZeroAt S p u)
    (hR_pos : 0 < R) :
    ∃ ε : ℝ, 0 < ε ∧ ε < R ∧
      ∀ t : ℝ, 0 < t → t < ε →
        ε * t ≤ Metric.infDist (p + t • u) S := by
  rcases exists_lower_bound_of_not_distanceQuotientZeroAt hnot with
    ⟨ε₀, hε₀_pos, hε₀⟩
  let ε : ℝ := min (ε₀ / 2) (R / 2)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    positivity
  have hε_lt_R : ε < R := by
    have hε_le : ε ≤ R / 2 := by
      dsimp [ε]
      exact min_le_right _ _
    nlinarith
  have hε_le_ε₀ : ε ≤ ε₀ := by
    have hε_le : ε ≤ ε₀ / 2 := by
      dsimp [ε]
      exact min_le_left _ _
    nlinarith
  refine ⟨ε, hε_pos, hε_lt_R, ?_⟩
  intro t ht_pos ht_lt
  have ht_lt_ε₀ : t < ε₀ := lt_of_lt_of_le ht_lt hε_le_ε₀
  have hlower₀ : ε₀ * t ≤ Metric.infDist (p + t • u) S :=
    hε₀ t ht_pos ht_lt_ε₀
  have hε_mul_le : ε * t ≤ ε₀ * t :=
    mul_le_mul_of_nonneg_right hε_le_ε₀ ht_pos.le
  exact hε_mul_le.trans hlower₀

/-- Norm expansion for the final algebra in Federer's proof of 4.8(11).
If `χ` is the extended point, `χ - t u` has length `r`, and the inner product
`u · χ` is small, then `χ` has the upper square-norm bound used in the
contradiction. -/
theorem norm_sq_extended_vector_lt_of_inner_lt
    {d : ℕ} {u χ : E d} {t r ε : ℝ}
    (hu_norm : ‖u‖ = 1)
    (ht_pos : 0 < t)
    (hoffset : ‖χ - t • u‖ = r)
    (hinner : ⟪u, χ⟫ < ε * r) :
    ‖χ‖ ^ 2 < r ^ 2 + 2 * ε * t * r := by
  let a : E d := χ - t • u
  have hχ : χ = t • u + a := by
    dsimp [a]
    abel
  have hnorm_tu : ‖t • u‖ ^ 2 = t ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu_norm, mul_one]
  have hinner_tu_a :
      ⟪t • u, a⟫ = t * (⟪u, χ⟫ - t) := by
    dsimp [a]
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu_norm]
    ring
  have ha_norm_sq : ‖a‖ ^ 2 = r ^ 2 := by
    dsimp [a]
    rw [hoffset]
  calc
    ‖χ‖ ^ 2 = ‖t • u + a‖ ^ 2 := by rw [hχ]
    _ = ‖t • u‖ ^ 2 + 2 * ⟪t • u, a⟫ + ‖a‖ ^ 2 := by
      rw [norm_add_sq_real]
    _ = t ^ 2 + 2 * t * (⟪u, χ⟫ - t) + r ^ 2 := by
      rw [hnorm_tu, hinner_tu_a, ha_norm_sq]
      ring
    _ < r ^ 2 + 2 * ε * t * r := by
      nlinarith

/-- The final scalar contradiction in Federer's proof of 4.8(11). -/
theorem federer_48_11_final_algebra_contradiction
    {d : ℕ} {χ : E d} {δ t r ε : ℝ}
    (hr_pos : 0 < r)
    (hlower : ε * t ≤ δ)
    (hproj_bound : (δ + r) ^ 2 ≤ ‖χ‖ ^ 2)
    (hχ_upper : ‖χ‖ ^ 2 < r ^ 2 + 2 * ε * t * r) :
    False := by
  have hδ_sq_nonneg : 0 ≤ δ ^ 2 := sq_nonneg δ
  nlinarith

/-- Along a unit ray based at a set point, the distance to the set is at most
the ray parameter. -/
theorem infDist_ray_le_radius_of_mem
    {d : ℕ} {S : Set (E d)} {p u : E d} {t : ℝ}
    (hpS : p ∈ S)
    (hu_norm : ‖u‖ = 1)
    (ht_nonneg : 0 ≤ t) :
    Metric.infDist (p + t • u) S ≤ t := by
  simpa [dist_normal_ray_base_of_unit hu_norm ht_nonneg] using
    Metric.infDist_le_dist_of_mem (x := p + t • u) hpS

/-- A positive lower bound on `infDist (p+t u) S` forces the ray point to lie
outside `S`. -/
theorem ray_not_mem_of_positive_infDist_lower
    {d : ℕ} {S : Set (E d)} {p u : E d} {ε t : ℝ}
    (hε_pos : 0 < ε)
    (ht_pos : 0 < t)
    (hlower : ε * t ≤ Metric.infDist (p + t • u) S) :
    p + t • u ∉ S := by
  intro hzS
  have hzero : Metric.infDist (p + t • u) S = 0 :=
    Metric.infDist_zero_of_mem hzS
  have hpos : 0 < ε * t := mul_pos hε_pos ht_pos
  nlinarith

/-- The selected projection of a point `p+t u` on a unit ray stays within
`δ(p+t u)+t` of the base point `p`. -/
theorem uniqueProjectionPoint_ray_dist_base_le
    {d : ℕ} {S : Set (E d)} {p u : E d} {t : ℝ}
    (hu_norm : ‖u‖ = 1)
    (ht_nonneg : 0 ≤ t)
    (hz_unp : p + t • u ∈ UniqueProjectionDomain S) :
    dist (uniqueProjectionPoint S (p + t • u)) p ≤
      Metric.infDist (p + t • u) S + t := by
  have hqz :
      dist (uniqueProjectionPoint S (p + t • u)) (p + t • u) =
        Metric.infDist (p + t • u) S := by
    simpa [dist_comm] using
      uniqueProjectionPoint_dist_eq_infDist (S := S) hz_unp
  have hzp : dist (p + t • u) p = t :=
    dist_normal_ray_base_of_unit hu_norm ht_nonneg
  calc
    dist (uniqueProjectionPoint S (p + t • u)) p
        ≤ dist (uniqueProjectionPoint S (p + t • u)) (p + t • u) +
            dist (p + t • u) p := dist_triangle _ _ _
    _ = Metric.infDist (p + t • u) S + t := by rw [hqz, hzp]

/-- The one-parameter moving-base extension used in Federer 4.8(11).
For sufficiently small `t`, the point
`p+t u+r grad δ(p+t u)` projects to `ξ(p+t u)`. -/
theorem federer_48_11_moving_extension_at_small_t
    {d : ℕ} {S : Set (E d)} {τ r ε t : ℝ} {p u : E d}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hr_nonneg : 0 ≤ r)
    (hgap : 3 * t + r < τ)
    (hu_norm : ‖u‖ = 1)
    (hε_pos : 0 < ε)
    (ht_pos : 0 < t)
    (hlower : ε * t ≤ Metric.infDist (p + t • u) S) :
    IsMetricProjection S
      ((p + t • u) + r • federerDistanceGradient S (p + t • u))
      (uniqueProjectionPoint S (p + t • u)) := by
  have ht_nonneg : 0 ≤ t := ht_pos.le
  have htτ : t < τ := by nlinarith [hr_nonneg]
  have hz_unp : p + t • u ∈ UniqueProjectionDomain S := by
    apply hlocal.ball_subset_uniqueProjectionDomain
    simpa [Metric.mem_ball, dist_normal_ray_base_of_unit hu_norm ht_nonneg]
      using htτ
  have hz_not_mem : p + t • u ∉ S :=
    ray_not_mem_of_positive_infDist_lower hε_pos ht_pos hlower
  have hδ_le : Metric.infDist (p + t • u) S ≤ t :=
    infDist_ray_le_radius_of_mem hlocal.1 hu_norm ht_nonneg
  have hq_dist :
      dist (uniqueProjectionPoint S (p + t • u)) p ≤
        Metric.infDist (p + t • u) S + t :=
    uniqueProjectionPoint_ray_dist_base_le
      hu_norm ht_nonneg hz_unp
  have hdist_add :
      dist (uniqueProjectionPoint S (p + t • u)) p +
          (Metric.infDist (p + t • u) S + r) < τ := by
    nlinarith
  exact
    uniqueProjectionPoint_gradient_extension_metricProjection
      hclosed hlocal hr_nonneg hz_unp hz_not_mem hdist_add

/-- The projection comparison against the fixed base point `p`, written as
the squared inequality used in the final algebra of Federer 4.8(11). -/
theorem federer_48_11_projection_square_bound_at_small_t
    {d : ℕ} {S : Set (E d)} {τ r ε t : ℝ} {p u : E d}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hr_nonneg : 0 ≤ r)
    (hgap : 3 * t + r < τ)
    (hu_norm : ‖u‖ = 1)
    (hε_pos : 0 < ε)
    (ht_pos : 0 < t)
    (hlower : ε * t ≤ Metric.infDist (p + t • u) S) :
    (Metric.infDist (p + t • u) S + r) ^ 2 ≤
      ‖t • u + r • federerDistanceGradient S (p + t • u)‖ ^ 2 := by
  let z : E d := p + t • u
  let δ : ℝ := Metric.infDist z S
  let q : E d := uniqueProjectionPoint S z
  let g : E d := federerDistanceGradient S z
  have ht_nonneg : 0 ≤ t := ht_pos.le
  have htτ : t < τ := by nlinarith [hr_nonneg, hgap]
  have hz_unp : z ∈ UniqueProjectionDomain S := by
    apply hlocal.ball_subset_uniqueProjectionDomain
    simpa [z, Metric.mem_ball,
      dist_normal_ray_base_of_unit hu_norm ht_nonneg] using htτ
  have hz_not_mem : z ∉ S := by
    simpa [z] using
      ray_not_mem_of_positive_infDist_lower hε_pos ht_pos
        (by simpa [z, δ] using hlower)
  have hg_norm : ‖g‖ = 1 := by
    simpa [g] using
      norm_federerDistanceGradient_eq_one
        (S := S) hz_unp hz_not_mem
  have hbase : q + δ • g = z := by
    simpa [q, δ, g] using
      uniqueProjectionPoint_add_infDist_smul_federerDistanceGradient
        (S := S) hz_unp hz_not_mem
  have hproj :
      IsMetricProjection S (z + r • g) q := by
    simpa [z, q, g] using
      federer_48_11_moving_extension_at_small_t
        hclosed hlocal hr_nonneg hgap hu_norm hε_pos ht_pos hlower
  have hleft_dist : dist (z + r • g) q = δ + r := by
    have hendpoint : z + r • g = q + (δ + r) • g := by
      rw [← hbase, add_smul]
      abel
    rw [hendpoint, dist_eq_norm]
    have hsub : q + (δ + r) • g - q = (δ + r) • g := by abel
    rw [hsub, norm_smul, Real.norm_eq_abs, hg_norm, mul_one]
    exact abs_of_nonneg (add_nonneg Metric.infDist_nonneg hr_nonneg)
  have hright_dist :
      dist (z + r • g) p = ‖t • u + r • g‖ := by
    rw [dist_eq_norm]
    have hsub : z + r • g - p = t • u + r • g := by
      dsimp [z]
      abel
    rw [hsub]
  have hdist_le :
      dist (z + r • g) q ≤ dist (z + r • g) p := by
    calc
      dist (z + r • g) q = Metric.infDist (z + r • g) S := hproj.2
      _ ≤ dist (z + r • g) p := Metric.infDist_le_dist_of_mem hlocal.1
  have hδr_le :
      δ + r ≤ ‖t • u + r • g‖ := by
    simpa [hleft_dist, hright_dist] using hdist_le
  exact (sq_le_sq₀
    (add_nonneg Metric.infDist_nonneg hr_nonneg)
    (norm_nonneg _)).2 hδr_le

/-- The extended point used in Federer 4.8(11) is at least `δ(t)+r` from
every point of `S`.  This is the projection inequality that survives the
compact limit. -/
theorem federer_48_11_extended_distance_lower_at_small_t
    {d : ℕ} {S : Set (E d)} {τ r ε t : ℝ} {p u y : E d}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hr_nonneg : 0 ≤ r)
    (hgap : 3 * t + r < τ)
    (hu_norm : ‖u‖ = 1)
    (hε_pos : 0 < ε)
    (ht_pos : 0 < t)
    (hlower : ε * t ≤ Metric.infDist (p + t • u) S)
    (hyS : y ∈ S) :
    Metric.infDist (p + t • u) S + r ≤
      dist ((p + t • u) +
        r • federerDistanceGradient S (p + t • u)) y := by
  let z : E d := p + t • u
  let δ : ℝ := Metric.infDist z S
  let q : E d := uniqueProjectionPoint S z
  let g : E d := federerDistanceGradient S z
  have ht_nonneg : 0 ≤ t := ht_pos.le
  have htτ : t < τ := by nlinarith [hr_nonneg, hgap]
  have hz_unp : z ∈ UniqueProjectionDomain S := by
    apply hlocal.ball_subset_uniqueProjectionDomain
    simpa [z, Metric.mem_ball,
      dist_normal_ray_base_of_unit hu_norm ht_nonneg] using htτ
  have hz_not_mem : z ∉ S := by
    simpa [z] using
      ray_not_mem_of_positive_infDist_lower hε_pos ht_pos
        (by simpa [z, δ] using hlower)
  have hg_norm : ‖g‖ = 1 := by
    simpa [g] using
      norm_federerDistanceGradient_eq_one
        (S := S) hz_unp hz_not_mem
  have hbase : q + δ • g = z := by
    simpa [q, δ, g] using
      uniqueProjectionPoint_add_infDist_smul_federerDistanceGradient
        (S := S) hz_unp hz_not_mem
  have hproj :
      IsMetricProjection S (z + r • g) q := by
    simpa [z, q, g] using
      federer_48_11_moving_extension_at_small_t
        hclosed hlocal hr_nonneg hgap hu_norm hε_pos ht_pos hlower
  have hleft_dist : dist (z + r • g) q = δ + r := by
    have hendpoint : z + r • g = q + (δ + r) • g := by
      rw [← hbase, add_smul]
      abel
    rw [hendpoint, dist_eq_norm]
    have hsub : q + (δ + r) • g - q = (δ + r) • g := by abel
    rw [hsub, norm_smul, Real.norm_eq_abs, hg_norm, mul_one]
    exact abs_of_nonneg (add_nonneg Metric.infDist_nonneg hr_nonneg)
  have hdist_le :
      dist (z + r • g) q ≤ dist (z + r • g) y := by
    calc
      dist (z + r • g) q = Metric.infDist (z + r • g) S := hproj.2
      _ ≤ dist (z + r • g) y := Metric.infDist_le_dist_of_mem hyS
  simpa [z, δ, g, hleft_dist] using hdist_le

/-- Compactness of the unit sphere applied to the normalized gradients
`grad δ(p+t_n u)` in Federer's proof of 4.8(11). -/
theorem exists_subseq_federerDistanceGradient_ray
    {d : ℕ} {S : Set (E d)} {τ ε : ℝ} {p u : E d}
    (hlocal : HasLocalReachAtLeast S p τ)
    (hu_norm : ‖u‖ = 1)
    (hε_pos : 0 < ε)
    (hετ : ε < τ)
    (hlower : ∀ t : ℝ, 0 < t → t < ε →
      ε * t ≤ Metric.infDist (p + t • u) S) :
    ∃ g : E d, ‖g‖ = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto
        (fun n : ℕ =>
          federerDistanceGradient S
            (p + federerContradictionScale ε (φ n) • u))
        Filter.atTop (𝓝 g) := by
  let gseq : ℕ → E d :=
    fun n => federerDistanceGradient S
      (p + federerContradictionScale ε n • u)
  have hgseq_sphere :
      ∀ n : ℕ, gseq n ∈ Metric.sphere (0 : E d) 1 := by
    intro n
    have ht_pos : 0 < federerContradictionScale ε n :=
      federerContradictionScale_pos hε_pos n
    have ht_lt : federerContradictionScale ε n < ε :=
      federerContradictionScale_lt hε_pos n
    have htτ : federerContradictionScale ε n < τ :=
      lt_trans ht_lt hετ
    have hz_unp :
        p + federerContradictionScale ε n • u ∈
          UniqueProjectionDomain S := by
      apply hlocal.ball_subset_uniqueProjectionDomain
      simpa [Metric.mem_ball,
        dist_normal_ray_base_of_unit hu_norm ht_pos.le] using htτ
    have hz_not_mem :
        p + federerContradictionScale ε n • u ∉ S :=
      ray_not_mem_of_positive_infDist_lower
        hε_pos ht_pos (hlower _ ht_pos ht_lt)
    have hnorm :
        ‖gseq n‖ = 1 := by
      dsimp [gseq]
      exact norm_federerDistanceGradient_eq_one
        (S := S) hz_unp hz_not_mem
    simp [gseq, hnorm]
  rcases (isCompact_sphere (0 : E d) 1).tendsto_subseq
      hgseq_sphere with
    ⟨g, hg_mem, φ, hφ_mono, hφ_tendsto⟩
  have hg_norm : ‖g‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hg_mem
  refine ⟨g, hg_norm, φ, hφ_mono, ?_⟩
  simpa [gseq, Function.comp_def] using hφ_tendsto

/-- The compact limit of Federer's extended gradients is a projected
radius-`r` normal vector.  This is the limiting paragraph in the proof of
Federer 4.8(11), expressed before applying the polar inequality. -/
theorem projectedNormalVectorAtRadius_of_subseq_federerDistanceGradient_ray_limit
    {d : ℕ} {S : Set (E d)} {τ r ε : ℝ} {p u g : E d}
    {φ : ℕ → ℕ}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hr_pos : 0 < r)
    (hu_norm : ‖u‖ = 1)
    (hε_pos : 0 < ε)
    (hε_gap : ε < (τ - r) / 4)
    (hlower : ∀ t : ℝ, 0 < t → t < ε →
      ε * t ≤ Metric.infDist (p + t • u) S)
    (hg_norm : ‖g‖ = 1)
    (hφ_mono : StrictMono φ)
    (hg_tendsto :
      Filter.Tendsto
        (fun n : ℕ =>
          federerDistanceGradient S
            (p + federerContradictionScale ε (φ n) • u))
        Filter.atTop (𝓝 g)) :
    ProjectedNormalVectorAtRadius S p r (r • g) := by
  have hr_nonneg : 0 ≤ r := hr_pos.le
  have hτ_pos : 0 < τ := hlocal.2.1
  have hscale_tendsto :
      Filter.Tendsto
        (fun n : ℕ => federerContradictionScale ε (φ n))
        Filter.atTop (𝓝 0) :=
    (federerContradictionScale_tendsto_zero ε).comp
      hφ_mono.tendsto_atTop
  have hδ_tendsto :
      Filter.Tendsto
        (fun n : ℕ =>
          Metric.infDist
            (p + federerContradictionScale ε (φ n) • u) S)
        Filter.atTop (𝓝 0) := by
    refine squeeze_zero
      (fun _ => Metric.infDist_nonneg)
      ?_ hscale_tendsto
    intro n
    exact
      infDist_ray_le_radius_of_mem
        hlocal.1 hu_norm
        (federerContradictionScale_pos hε_pos (φ n)).le
  have hz_tendsto :
      Filter.Tendsto
        (fun n : ℕ => p + federerContradictionScale ε (φ n) • u)
        Filter.atTop (𝓝 p) := by
    have hsmul :
        Filter.Tendsto
          (fun n : ℕ => federerContradictionScale ε (φ n) • u)
          Filter.atTop (𝓝 ((0 : ℝ) • u)) :=
      hscale_tendsto.smul tendsto_const_nhds
    simpa using tendsto_const_nhds.add hsmul
  have hendpoint_tendsto :
      Filter.Tendsto
        (fun n : ℕ =>
          (p + federerContradictionScale ε (φ n) • u) +
            r • federerDistanceGradient S
              (p + federerContradictionScale ε (φ n) • u))
        Filter.atTop (𝓝 (p + r • g)) := by
    have hg_smul :
        Filter.Tendsto
          (fun n : ℕ =>
            r • federerDistanceGradient S
              (p + federerContradictionScale ε (φ n) • u))
          Filter.atTop (𝓝 (r • g)) :=
      tendsto_const_nhds.smul hg_tendsto
    simpa [add_assoc] using hz_tendsto.add hg_smul
  have hdist_lower :
      ∀ y : E d, y ∈ S → r ≤ dist (p + r • g) y := by
    intro y hyS
    have hleft_tendsto :
        Filter.Tendsto
          (fun n : ℕ =>
            Metric.infDist
              (p + federerContradictionScale ε (φ n) • u) S + r)
          Filter.atTop (𝓝 (0 + r)) :=
      hδ_tendsto.add tendsto_const_nhds
    have hright_tendsto :
        Filter.Tendsto
          (fun n : ℕ =>
            dist
              ((p + federerContradictionScale ε (φ n) • u) +
                r • federerDistanceGradient S
                  (p + federerContradictionScale ε (φ n) • u))
              y)
          Filter.atTop (𝓝 (dist (p + r • g) y)) :=
      hendpoint_tendsto.dist tendsto_const_nhds
    have hineq :
        ∀ n : ℕ,
          Metric.infDist
              (p + federerContradictionScale ε (φ n) • u) S + r
            ≤
              dist
                ((p + federerContradictionScale ε (φ n) • u) +
                  r • federerDistanceGradient S
                    (p + federerContradictionScale ε (φ n) • u))
                y := by
      intro n
      have ht_pos : 0 < federerContradictionScale ε (φ n) :=
        federerContradictionScale_pos hε_pos (φ n)
      have ht_lt : federerContradictionScale ε (φ n) < ε :=
        federerContradictionScale_lt hε_pos (φ n)
      have hgap :
          3 * federerContradictionScale ε (φ n) + r < τ := by
        have ht_gap :
            federerContradictionScale ε (φ n) < (τ - r) / 4 :=
          lt_trans ht_lt hε_gap
        nlinarith
      exact
        federer_48_11_extended_distance_lower_at_small_t
          hclosed hlocal hr_nonneg hgap hu_norm hε_pos ht_pos
          (hlower _ ht_pos ht_lt) hyS
    have hle :=
      le_of_tendsto_of_tendsto'
        hleft_tendsto hright_tendsto hineq
    simpa using hle
  have hv_norm : ‖r • g‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hg_norm, mul_one]
  have hdist_base : dist (p + r • g) p = r := by
    rw [dist_eq_norm]
    have hsub : p + r • g - p = r • g := by abel
    rw [hsub, hv_norm]
  have hle_inf :
      r ≤ Metric.infDist (p + r • g) S := by
    rw [Metric.le_infDist ⟨p, hlocal.1⟩]
    intro y hyS
    exact hdist_lower y hyS
  have hinf_le :
      Metric.infDist (p + r • g) S ≤ r := by
    simpa [hdist_base] using
      Metric.infDist_le_dist_of_mem
        (x := p + r • g) hlocal.1
  have hinf_eq :
      Metric.infDist (p + r • g) S = r :=
    le_antisymm hinf_le hle_inf
  refine ⟨hv_norm, hlocal.1, ?_⟩
  rw [hdist_base, hinf_eq]

/-- Distance-quotient zero gives actual set points arbitrarily close to the
ray `p + t w`; this is just the defining property of `infDist`. -/
theorem DistanceQuotientZeroAt.exists_near_ray_point
    {d : ℕ} {S : Set (E d)} {p w : E d}
    (hpS : p ∈ S)
    (hquot : DistanceQuotientZeroAt S p w)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, ∃ q : E d,
      0 < t ∧ t < δ ∧ q ∈ S ∧
        dist (p + t • w) q < δ * t := by
  rcases hquot δ hδ with ⟨t, ht_pos, htδ, hdist⟩
  rcases
      (Metric.infDist_lt_iff (x := p + t • w) (s := S) ⟨p, hpS⟩).mp
        hdist with
    ⟨q, hqS, hqdist⟩
  exact ⟨t, q, ht_pos, htδ, hqS, hqdist⟩

/-- If `u` is close to a nonzero vector `w`, then normalizing `u` to the
length of `w` keeps it close to `w`.  This is the norm algebra behind Federer
4.8(10). -/
theorem normalized_secant_error_lt
    {d : ℕ} {w u : E d} {η ε : ℝ}
    (hηw : η < ‖w‖)
    (hηε : 2 * η < ε)
    (hclose : ‖u - w‖ < η) :
    ‖w - (‖w‖ / ‖u‖) • u‖ < ε := by
  have hu_ne : u ≠ 0 := by
    intro hu
    have hw_lt_eta : ‖w‖ < η := by
      simpa [hu, norm_neg] using hclose
    linarith
  have hnormu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
  have htri :
      ‖w - (‖w‖ / ‖u‖) • u‖ ≤
        ‖w - u‖ + ‖u - (‖w‖ / ‖u‖) • u‖ := by
    calc
      ‖w - (‖w‖ / ‖u‖) • u‖ =
          ‖(w - u) + (u - (‖w‖ / ‖u‖) • u)‖ := by
        congr 1
        abel
      _ ≤ ‖w - u‖ + ‖u - (‖w‖ / ‖u‖) • u‖ :=
        norm_add_le _ _
  have hsecond :
      ‖u - (‖w‖ / ‖u‖) • u‖ = |‖u‖ - ‖w‖| := by
    calc
      ‖u - (‖w‖ / ‖u‖) • u‖ =
          ‖(1 - ‖w‖ / ‖u‖) • u‖ := by
        congr 1
        module
      _ = |1 - ‖w‖ / ‖u‖| * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ = |‖u‖ - ‖w‖| := by
        calc
          |1 - ‖w‖ / ‖u‖| * ‖u‖ =
              |1 - ‖w‖ / ‖u‖| * |‖u‖| := by
            rw [abs_of_nonneg (norm_nonneg u)]
          _ = |(1 - ‖w‖ / ‖u‖) * ‖u‖| := by
            rw [← abs_mul]
          _ = |‖u‖ - ‖w‖| := by
            congr 1
            field_simp [hnormu_ne]
  have hbound :
      ‖w - (‖w‖ / ‖u‖) • u‖ ≤ ‖u - w‖ + ‖u - w‖ := by
    calc
      ‖w - (‖w‖ / ‖u‖) • u‖
          ≤ ‖w - u‖ + ‖u - (‖w‖ / ‖u‖) • u‖ := htri
      _ = ‖u - w‖ + |‖u‖ - ‖w‖| := by
        rw [norm_sub_rev, hsecond]
      _ ≤ ‖u - w‖ + ‖u - w‖ := by
        exact add_le_add le_rfl (abs_norm_sub_norm_le u w)
  have htwice : ‖u - w‖ + ‖u - w‖ < 2 * η := by
    nlinarith [hclose]
  exact lt_of_le_of_lt hbound (lt_trans htwice hηε)

/-- Rescaled-close algebra in the exact form needed for the secant
`a = q - p`. -/
theorem secant_estimate_of_rescaled_close
    {d : ℕ} {w a : E d} {t η ε : ℝ}
    (ht_pos : 0 < t)
    (hηw : η < ‖w‖)
    (hηε : 2 * η < ε)
    (hclose : ‖(1 / t) • a - w‖ < η) :
    ‖w - (‖w‖ / ‖a‖) • a‖ < ε := by
  let u : E d := (1 / t) • a
  have hu_close : ‖u - w‖ < η := by
    simpa [u] using hclose
  have hu_ne : u ≠ 0 := by
    intro hu
    have hw_lt_eta : ‖w‖ < η := by
      simpa [hu, norm_neg] using hu_close
    linarith
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hnormu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
  have ha_eq : a = t • u := by
    dsimp [u]
    rw [smul_smul]
    have htinv : t * (1 / t) = 1 := by
      field_simp [ht_ne]
    rw [htinv, one_smul]
  have hnorma : ‖a‖ = t * ‖u‖ := by
    rw [ha_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
  have hsecant_eq :
      (‖w‖ / ‖a‖) • a = (‖w‖ / ‖u‖) • u := by
    calc
      (‖w‖ / ‖a‖) • a = (‖w‖ / ‖a‖) • (t • u) := by
        rw [ha_eq]
      _ = ((‖w‖ / ‖a‖) * t) • u := by
        rw [smul_smul]
      _ = (‖w‖ / ‖u‖) • u := by
        congr 1
        rw [hnorma]
        field_simp [ht_ne, hnormu_ne]
  rw [hsecant_eq]
  exact normalized_secant_error_lt hηw hηε hu_close

/-- The zero direction has zero distance quotient at every point of the set. -/
theorem distanceQuotientZeroAt_zero
    {d : ℕ} {S : Set (E d)} {p : E d}
    (hpS : p ∈ S) :
    DistanceQuotientZeroAt S p 0 := by
  intro ε hε
  refine ⟨ε / 2, by positivity, by linarith, ?_⟩
  simp only [smul_zero, add_zero]
  rw [Metric.infDist_zero_of_mem hpS]
  positivity

/-- Positive scaling preserves the distance-quotient-zero condition. -/
theorem DistanceQuotientZeroAt.smul_pos
    {d : ℕ} {S : Set (E d)} {p u : E d} {a : ℝ}
    (hquot : DistanceQuotientZeroAt S p u)
    (ha_pos : 0 < a) :
    DistanceQuotientZeroAt S p (a • u) := by
  intro ε hε
  let γ : ℝ := min (a * ε) (ε / a)
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    exact lt_min (mul_pos ha_pos hε) (div_pos hε ha_pos)
  rcases hquot γ hγ_pos with ⟨t, ht_pos, ht_lt, hδ_lt⟩
  refine ⟨t / a, div_pos ht_pos ha_pos, ?_, ?_⟩
  · have ht_lt_aε : t < a * ε := lt_of_lt_of_le ht_lt (min_le_left _ _)
    have ht_lt_εa : t < ε * a := by
      simpa [mul_comm] using ht_lt_aε
    exact (div_lt_iff₀ ha_pos).2 ht_lt_εa
  · have hγ_le : γ ≤ ε / a := min_le_right _ _
    have hδ_bound : Metric.infDist (p + t • u) S < (ε / a) * t :=
      lt_of_lt_of_le hδ_lt (mul_le_mul_of_nonneg_right hγ_le ht_pos.le)
    have hray : p + (t / a) • (a • u) = p + t • u := by
      rw [smul_smul]
      have hscale : t / a * a = t := by
        field_simp [ha_pos.ne']
      rw [hscale]
    rw [hray]
    have hrhs : (ε / a) * t = ε * (t / a) := by ring
    simpa [hrhs] using hδ_bound

/-- It is enough to prove the distance-quotient condition for the normalized
direction. -/
theorem DistanceQuotientZeroAt.of_normalized
    {d : ℕ} {S : Set (E d)} {p w : E d}
    (hw_ne : w ≠ 0)
    (hquot : DistanceQuotientZeroAt S p ((‖w‖)⁻¹ • w)) :
    DistanceQuotientZeroAt S p w := by
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hscaled :
      DistanceQuotientZeroAt S p (‖w‖ • ((‖w‖)⁻¹ • w)) :=
    hquot.smul_pos hw_norm_pos
  simpa [smul_smul, mul_inv_cancel₀ hw_norm_pos.ne'] using hscaled

/-- Federer 4.8(10), one direction: distance-quotient zero implies the
epsilon/secant definition of the tangent cone. -/
theorem federerTangentConeAt_of_distanceQuotientZeroAt
    {d : ℕ} {S : Set (E d)} {p w : E d}
    (hpS : p ∈ S)
    (hquot : DistanceQuotientZeroAt S p w) :
    FedererTangentConeAt S p w := by
  by_cases hw_zero : w = 0
  · exact Or.inl hw_zero
  · right
    intro ε hε
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_zero
    let η : ℝ :=
      min (ε / 4)
        (min (‖w‖ / 2) (min 1 (ε / (4 * (‖w‖ + 1)))))
    have hη_pos : 0 < η := by
      dsimp [η]
      positivity
    have hη_eps4 : η ≤ ε / 4 := by
      dsimp [η]
      exact min_le_left _ _
    have hη_w2 : η ≤ ‖w‖ / 2 := by
      dsimp [η]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hη_le_one : η ≤ 1 := by
      dsimp [η]
      exact le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _))
    have hη_epsw : η ≤ ε / (4 * (‖w‖ + 1)) := by
      dsimp [η]
      exact le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _))
    have hη_lt_w : η < ‖w‖ := by
      nlinarith
    have h2η_lt_eps : 2 * η < ε := by
      nlinarith
    rcases hquot.exists_near_ray_point hpS hη_pos with
      ⟨t, q, ht_pos, ht_lt_eta, hqS, hqdist_lt⟩
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hdist_eq :
        dist (p + t • w) q =
          t * ‖w - (1 / t) • (q - p)‖ := by
      rw [dist_eq_norm]
      have hsub :
          p + t • w - q =
            t • (w - (1 / t) • (q - p)) := by
        calc
          p + t • w - q = t • w - (q - p) := by
            abel
          _ = t • (w - (1 / t) • (q - p)) := by
            rw [smul_sub, smul_smul]
            have htinv : t * (1 / t) = 1 := by
              field_simp [ht_ne]
            rw [htinv, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hclose_w : ‖w - (1 / t) • (q - p)‖ < η := by
      have htmp := hqdist_lt
      rw [hdist_eq] at htmp
      nlinarith
    have hclose : ‖(1 / t) • (q - p) - w‖ < η := by
      simpa [norm_sub_rev] using hclose_w
    have hqp_ne : q - p ≠ 0 := by
      intro hzero
      have hw_lt_eta : ‖w‖ < η := by
        simpa [hzero, norm_neg] using hclose
      linarith
    have hqp_norm_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr hqp_ne
    have hqnorm_le :
        ‖q - p‖ ≤ dist (p + t • w) q + t * ‖w‖ := by
      calc
        ‖q - p‖ = ‖(q - (p + t • w)) + t • w‖ := by
          congr 1
          abel
        _ ≤ ‖q - (p + t • w)‖ + ‖t • w‖ := norm_add_le _ _
        _ = dist (p + t • w) q + t * ‖w‖ := by
          rw [dist_eq_norm, norm_sub_rev q (p + t • w), norm_smul,
            Real.norm_eq_abs, abs_of_pos ht_pos]
    have hqnorm_lt_bound :
        ‖q - p‖ < η * t + t * ‖w‖ := by
      have hadd :
          dist (p + t • w) q + t * ‖w‖ < η * t + t * ‖w‖ := by
        simpa [add_comm, add_left_comm, add_assoc] using
          add_lt_add_right hqdist_lt (t * ‖w‖)
      exact lt_of_le_of_lt hqnorm_le hadd
    have hden_pos : 0 < 4 * (‖w‖ + 1) := by
      positivity
    have hη_mul_le : η * (4 * (‖w‖ + 1)) ≤ ε := by
      have hmul :=
        mul_le_mul_of_nonneg_right hη_epsw (le_of_lt hden_pos)
      have hcancel :
          (ε / (4 * (‖w‖ + 1))) * (4 * (‖w‖ + 1)) = ε := by
        field_simp [ne_of_gt hden_pos]
      simpa [hcancel] using hmul
    have hηN_le_eps4 : η * (‖w‖ + 1) ≤ ε / 4 := by
      nlinarith
    have hqnorm_lt_eps : ‖q - p‖ < ε := by
      have hsum :
          η * t + t * ‖w‖ = t * (η + ‖w‖) := by ring
      have hplus_pos : 0 < η + ‖w‖ := by positivity
      have hplus_le : η + ‖w‖ ≤ ‖w‖ + 1 := by nlinarith
      calc
        ‖q - p‖ < η * t + t * ‖w‖ := hqnorm_lt_bound
        _ = t * (η + ‖w‖) := hsum
        _ < η * (η + ‖w‖) :=
          mul_lt_mul_of_pos_right ht_lt_eta hplus_pos
        _ ≤ η * (‖w‖ + 1) :=
          mul_le_mul_of_nonneg_left hplus_le (le_of_lt hη_pos)
        _ ≤ ε / 4 := hηN_le_eps4
        _ < ε := by nlinarith
    have hsecant_lt :
        ‖w - (‖w‖ / ‖q - p‖) • (q - p)‖ < ε :=
      secant_estimate_of_rescaled_close
        ht_pos hη_lt_w h2η_lt_eps hclose
    exact ⟨q, hqS, hqp_norm_pos, hqnorm_lt_eps, hsecant_lt⟩

/-- Federer 4.8(11), unit-direction core.  This is the statement matching the
normalization used in Federer's proof: assume `‖u‖ = 1`, contradict a positive
lower distance quotient, extend the moving projected normals to radius `r`,
take a compact limit, and use the polar hypothesis. -/
theorem distanceQuotientZeroAt_unit_of_polar_projectedNormalConeAtRadius
    {d : ℕ} {S : Set (E d)} {τ r : ℝ} {p u : E d}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hr_pos : 0 < r) (hrτ : r < τ)
    (hu_norm : ‖u‖ = 1)
    (hu_polar : u ∈ PolarCone (ProjectedNormalConeAtRadius S p r)) :
    DistanceQuotientZeroAt S p u := by
  by_contra hnot
  have hgap_pos : 0 < (τ - r) / 4 := by nlinarith
  rcases exists_small_lower_bound_of_not_distanceQuotientZeroAt
      (S := S) (p := p) (u := u) hnot hgap_pos with
    ⟨ε, hε_pos, hε_gap, hlower⟩
  have hετ : ε < τ := by
    have hτ_pos : 0 < τ := hlocal.2.1
    nlinarith
  rcases exists_subseq_federerDistanceGradient_ray
      (S := S) (τ := τ) (ε := ε) (p := p) (u := u)
      hlocal hu_norm hε_pos hετ hlower with
    ⟨g, hg_norm, φ, hφ_mono, hg_tendsto⟩
  have hv_projected :
      ProjectedNormalVectorAtRadius S p r (r • g) :=
    projectedNormalVectorAtRadius_of_subseq_federerDistanceGradient_ray_limit
      hclosed hlocal hr_pos hu_norm hε_pos hε_gap hlower
      hg_norm hφ_mono hg_tendsto
  have hv_cone :
      r • g ∈ ProjectedNormalConeAtRadius S p r := by
    exact Or.inr ⟨1, r • g, zero_lt_one, hv_projected, by simp⟩
  have hpolar_limit : ⟪u, r • g⟫ ≤ 0 :=
    hu_polar (r • g) hv_cone
  have hlimit_inner_lt : ⟪u, r • g⟫ < ε * r := by
    have hεr_pos : 0 < ε * r := mul_pos hε_pos hr_pos
    linarith
  have hscale_tendsto :
      Filter.Tendsto
        (fun n : ℕ => federerContradictionScale ε (φ n))
        Filter.atTop (𝓝 0) :=
    (federerContradictionScale_tendsto_zero ε).comp
      hφ_mono.tendsto_atTop
  have hχ_tendsto :
      Filter.Tendsto
        (fun n : ℕ =>
          federerContradictionScale ε (φ n) • u +
            r • federerDistanceGradient S
              (p + federerContradictionScale ε (φ n) • u))
        Filter.atTop (𝓝 (r • g)) := by
    have hfirst :
        Filter.Tendsto
          (fun n : ℕ => federerContradictionScale ε (φ n) • u)
          Filter.atTop (𝓝 ((0 : E d))) := by
      have hfirst₀ :
          Filter.Tendsto
            (fun n : ℕ => federerContradictionScale ε (φ n) • u)
            Filter.atTop (𝓝 ((0 : ℝ) • u)) :=
        hscale_tendsto.smul tendsto_const_nhds
      simpa using hfirst₀
    have hsecond :
        Filter.Tendsto
          (fun n : ℕ =>
            r • federerDistanceGradient S
              (p + federerContradictionScale ε (φ n) • u))
          Filter.atTop (𝓝 (r • g)) :=
      tendsto_const_nhds.smul hg_tendsto
    simpa using hfirst.add hsecond
  have hinner_eventually :
      ∀ᶠ n : ℕ in Filter.atTop,
        ⟪u,
          federerContradictionScale ε (φ n) • u +
            r • federerDistanceGradient S
              (p + federerContradictionScale ε (φ n) • u)⟫ <
          ε * r := by
    have hinner_tendsto :
        Filter.Tendsto
          (fun n : ℕ =>
            ⟪u,
              federerContradictionScale ε (φ n) • u +
                r • federerDistanceGradient S
                  (p + federerContradictionScale ε (φ n) • u)⟫)
          Filter.atTop (𝓝 ⟪u, r • g⟫) :=
      tendsto_const_nhds.inner hχ_tendsto
    exact hinner_tendsto
      (isOpen_Iio.mem_nhds hlimit_inner_lt)
  rcases (Filter.eventually_atTop.1 hinner_eventually) with
    ⟨N, hN⟩
  let t : ℝ := federerContradictionScale ε (φ N)
  let gN : E d := federerDistanceGradient S (p + t • u)
  have ht_pos : 0 < t := by
    dsimp [t]
    exact federerContradictionScale_pos hε_pos (φ N)
  have ht_lt : t < ε := by
    dsimp [t]
    exact federerContradictionScale_lt hε_pos (φ N)
  have hlower_t : ε * t ≤ Metric.infDist (p + t • u) S :=
    hlower t ht_pos ht_lt
  have hgap_t : 3 * t + r < τ := by
    have ht_gap : t < (τ - r) / 4 := lt_trans ht_lt hε_gap
    nlinarith
  have hinner_t :
      ⟪u, t • u + r • gN⟫ < ε * r := by
    have hNle : N ≤ N := le_rfl
    simpa [t, gN] using hN N hNle
  have hproj_bound :
      (Metric.infDist (p + t • u) S + r) ^ 2 ≤
        ‖t • u + r • gN‖ ^ 2 := by
    simpa [t, gN] using
      federer_48_11_projection_square_bound_at_small_t
        hclosed hlocal hr_pos.le hgap_t hu_norm hε_pos
        ht_pos hlower_t
  have htτ : t < τ := by nlinarith [hr_pos.le, hgap_t]
  have hz_unp :
      p + t • u ∈ UniqueProjectionDomain S := by
    apply hlocal.ball_subset_uniqueProjectionDomain
    simpa [Metric.mem_ball,
      dist_normal_ray_base_of_unit hu_norm ht_pos.le] using htτ
  have hz_not_mem : p + t • u ∉ S :=
    ray_not_mem_of_positive_infDist_lower hε_pos ht_pos hlower_t
  have hgN_norm : ‖gN‖ = 1 := by
    dsimp [gN]
    exact norm_federerDistanceGradient_eq_one
      (S := S) hz_unp hz_not_mem
  have hoffset : ‖(t • u + r • gN) - t • u‖ = r := by
    have hsub : (t • u + r • gN) - t • u = r • gN := by abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
      hgN_norm, mul_one]
  have hupper :
      ‖t • u + r • gN‖ ^ 2 < r ^ 2 + 2 * ε * t * r :=
    norm_sq_extended_vector_lt_of_inner_lt
      hu_norm ht_pos hoffset hinner_t
  exact
    federer_48_11_final_algebra_contradiction
      hr_pos hlower_t hproj_bound hupper

/-- Federer 4.8(11): if `w` is polar to every projected radius-`r` normal
vector, then the distance quotient of `S` in direction `w` at `p` is zero.

The nonzero case is reduced to Federer's unit-direction proof by positive
scaling. -/
theorem distanceQuotientZeroAt_of_polar_projectedNormalConeAtRadius
    {d : ℕ} {S : Set (E d)} {τ r : ℝ} {p : E d}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hr_pos : 0 < r) (hrτ : r < τ)
    {w : E d}
    (hw_polar : w ∈ PolarCone (ProjectedNormalConeAtRadius S p r)) :
    DistanceQuotientZeroAt S p w := by
  by_cases hw_zero : w = 0
  · simpa [hw_zero] using distanceQuotientZeroAt_zero (S := S) hlocal.1
  · refine DistanceQuotientZeroAt.of_normalized hw_zero ?_
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_zero
    have hunit_norm : ‖(‖w‖)⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hw_norm_pos),
        inv_mul_cancel₀ hw_norm_pos.ne']
    have hunit_polar :
        (‖w‖)⁻¹ • w ∈
          PolarCone (ProjectedNormalConeAtRadius S p r) := by
      intro v hv
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos
        (inv_nonneg.mpr (norm_nonneg w)) (hw_polar v hv)
    exact
      distanceQuotientZeroAt_unit_of_polar_projectedNormalConeAtRadius
        hclosed hlocal hr_pos hrτ hunit_norm hunit_polar

/-- Federer 4.8(11), subset form: the polar of the projected radius cone lies
in the distance-quotient tangent criterion. -/
theorem polar_projectedNormalConeAtRadius_subset_distanceQuotientZeroAt
    {d : ℕ} {S : Set (E d)} {τ r : ℝ} {p : E d}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hr_pos : 0 < r) (hrτ : r < τ) :
    PolarCone (ProjectedNormalConeAtRadius S p r) ⊆
      {w : E d | DistanceQuotientZeroAt S p w} := by
  intro w hw_polar
  exact distanceQuotientZeroAt_of_polar_projectedNormalConeAtRadius
    hclosed hlocal hr_pos hrτ hw_polar

/-- Federer 4.8(11) plus 4.8(10): vectors polar to all projected radius
vectors are tangent vectors. -/
theorem polar_projectedNormalConeAtRadius_subset_federerTangentCone
    {d : ℕ} {S : Set (E d)} {τ r : ℝ} {p : E d}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hr_pos : 0 < r) (hrτ : r < τ) :
    PolarCone (ProjectedNormalConeAtRadius S p r) ⊆
      {w : E d | FedererTangentConeAt S p w} := by
  intro w hw_polar
  exact federerTangentConeAt_of_distanceQuotientZeroAt hlocal.1
    (polar_projectedNormalConeAtRadius_subset_distanceQuotientZeroAt
      hclosed hlocal hr_pos hrτ hw_polar)

/-- The bipolar theorem applied to the projected radius cone. -/
theorem projectedNormalConeAtRadius_bipolar_subset
    {d : ℕ} {S : Set (E d)} {τ r : ℝ} {p : E d}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hr_pos : 0 < r) (hrτ : r < τ) :
    PolarCone (PolarCone (ProjectedNormalConeAtRadius S p r)) ⊆
      ProjectedNormalConeAtRadius S p r :=
  bipolar_subset_of_isClosedConvexCone
    (projectedNormalConeAtRadius_isClosedConvexCone
      hclosed hlocal hr_pos hrτ)

/-- Pure polar assembly: if the polar of a candidate cone is tangent and the
candidate cone contains its bipolar, then Federer's normal cone is contained in
the candidate cone. -/
theorem federerNormalCone_subset_of_polar_subset_tangent_of_bipolar
    {d : ℕ} {S : Set (E d)} {p : E d} {C : Set (E d)}
    (hpolar_tangent :
      PolarCone C ⊆ {w : E d | FedererTangentConeAt S p w})
    (hbipolar : PolarCone (PolarCone C) ⊆ C) :
    FedererNormalConeAt S p ⊆ C := by
  intro n hn
  apply hbipolar
  intro y hy
  exact hn y (hpolar_tangent hy)

/-- A normal ray projection at any positive radius gives a Federer-normal
direction.  This is just the conic rescaling of Federer 4.8(2). -/
theorem normalRayProjectsTo_direction_mem_federerNormalCone
    {d : ℕ} {S : Set (E d)} {p u : E d} {σ : ℝ}
    (hσ_pos : 0 < σ) (hproj : NormalRayProjectsTo S p u σ) :
    u ∈ FedererNormalConeAt S p := by
  have hσu :
      σ • u ∈ FedererNormalConeAt S p := by
    simpa using
      metricProjection_vector_mem_federerNormalCone
        (S := S) (p := p) (v := σ • u) hproj.1
  have hscaled :
      σ⁻¹ • (σ • u) ∈ FedererNormalConeAt S p :=
    federerNormalCone_smul_of_nonneg hσu (inv_nonneg.mpr hσ_pos.le)
  simpa [smul_smul, inv_mul_cancel₀ hσ_pos.ne', one_smul] using hscaled

/-- Hard half of Federer 4.8(12): below the local reach, every Federer-normal
vector belongs to the nonnegative cone generated by projected vectors of a fixed
smaller radius.

This is the inclusion of Federer 4.8(12) that the development uses; the reverse
inclusion is not needed anywhere and is not proved here. -/
theorem federer_normalCone_subset_projectedNormalConeAtRadius
    {d : ℕ} {S : Set (E d)} {τ r : ℝ} {p : E d}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hr_pos : 0 < r) (hrτ : r < τ) :
    FedererNormalConeAt S p ⊆ ProjectedNormalConeAtRadius S p r := by
  exact
    federerNormalCone_subset_of_polar_subset_tangent_of_bipolar
      (S := S) (p := p)
      (C := ProjectedNormalConeAtRadius S p r)
      (polar_projectedNormalConeAtRadius_subset_federerTangentCone
        hclosed hlocal hr_pos hrτ)
      (projectedNormalConeAtRadius_bipolar_subset hclosed hlocal hr_pos hrτ)

/-- Algebraic extraction from Federer 4.8(12): a unit normal direction is
realized as a metric projection at the corresponding point on the normal ray.

This is the second standard geometric fact behind the exterior-ball source. -/
theorem federer_normal_cone_realized_by_metricProjection
    {d : ℕ} {S : Set (E d)} {τ : ℝ} {p u : E d}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hu_normal : u ∈ FedererNormalConeAt S p)
    (hu_norm : ‖u‖ = 1) :
    ∀ {ρ : ℝ}, 0 < ρ → ρ < τ →
      IsMetricProjection S (p + ρ • u) p := by
  intro ρ hρ_pos hρτ
  have hu_projected :
      u ∈ ProjectedNormalConeAtRadius S p ρ :=
    federer_normalCone_subset_projectedNormalConeAtRadius
      hclosed hlocal hρ_pos hρτ hu_normal
  rcases hu_projected with hu_zero |
    ⟨a, v, ha_pos, hv_projected, hu_eq⟩
  · have hu_norm_zero : ‖u‖ = 0 := by simp [hu_zero]
    linarith
  rcases hv_projected with ⟨hv_norm, hv_metric⟩
  have haρ : a * ρ = 1 := by
    have hnorm_eq : ‖u‖ = ‖a • v‖ := congrArg norm hu_eq
    rw [hu_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha_pos, hv_norm] at hnorm_eq
    nlinarith
  have hρa : ρ * a = 1 := by nlinarith
  have hv_eq : ρ • u = v := by
    calc
      ρ • u = ρ • (a • v) := by rw [hu_eq]
      _ = (ρ * a) • v := by rw [smul_smul]
      _ = v := by rw [hρa, one_smul]
  simpa [hv_eq] using hv_metric

/-- Federer 4.8(12), in the production `NormalRayProjectsTo` form: the local
reach hypothesis supplies uniqueness after the standard metric-projection
realization theorem supplies nearest-point realization. -/
theorem federer_normal_cone_realized_by_projection
    {d : ℕ} {S : Set (E d)} {τ : ℝ} {p u : E d}
    (hclosed : IsClosed S)
    (hlocal : HasLocalReachAtLeast S p τ)
    (hu_normal : u ∈ FedererNormalConeAt S p)
    (hu_norm : ‖u‖ = 1) :
    ∀ {ρ : ℝ}, 0 < ρ → ρ < τ →
      NormalRayProjectsTo S p u ρ := by
  intro ρ hρ_pos hρτ
  have hmetric : IsMetricProjection S (p + ρ • u) p :=
    federer_normal_cone_realized_by_metricProjection
      hclosed hlocal hu_normal hu_norm hρ_pos hρτ
  have hdist_lt : dist (p + ρ • u) p < τ := by
    rw [dist_normal_ray_base_of_unit hu_norm hρ_pos.le]
    exact hρτ
  exact hlocal.uniqueMetricProjection_of_metricProjection hdist_lt hmetric

/-- A realized normal-ray projection gives the exterior-ball condition. -/
theorem normal_ray_projection_to_exterior_ball
    {d : ℕ} {S : Set (E d)} {p u : E d}
    (hu_norm : ‖u‖ = 1)
    {ρ : ℝ} (hρ_nonneg : 0 ≤ ρ)
    (hproj : NormalRayProjectsTo S p u ρ) :
    ExteriorBallOnNormalRay S p u ρ := by
  intro q hqS
  have hdist_center_p : dist (p + ρ • u) p = ρ := by
    exact dist_normal_ray_base_of_unit hu_norm hρ_nonneg
  calc
    ρ = dist (p + ρ • u) p := hdist_center_p.symm
    _ = Metric.infDist (p + ρ • u) S := hproj.1.2
    _ ≤ dist (p + ρ • u) q := Metric.infDist_le_dist_of_mem hqS

/-- Substep 1: a nonzero projection vector gives a unit proximal normal. -/
theorem projection_vector_is_unit_proximal_normal
    {d : ℕ} {S : Set (E d)} {τ : ℝ}
    (hreach : HasReachAtLeast S τ)
    {x : E d} (hxτ : Metric.infDist x S < τ)
    (hnorm : 0 < ‖x - nearestPointOfReach hreach x‖) :
    UnitProximalNormalAt S
      (nearestPointOfReach hreach x)
      ((‖x - nearestPointOfReach hreach x‖)⁻¹ •
        (x - nearestPointOfReach hreach x)) := by
  let p : E d := nearestPointOfReach hreach x
  let u : E d := (‖x - p‖)⁻¹ • (x - p)
  have hcanon_raw := nearestPointOfReach_spec hreach hxτ
  have hcanon : IsMetricProjection S x p := by
    exact ⟨by simpa [p] using hcanon_raw.1,
      by simpa [p] using hcanon_raw.2⟩
  have hu_norm : ‖u‖ = 1 := by
    change ‖(‖x - p‖)⁻¹ • (x - p)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
      inv_mul_cancel₀ hnorm.ne']
  have hcenter : p + ‖x - p‖ • u = x := by
    change p + ‖x - p‖ • ((‖x - p‖)⁻¹ • (x - p)) = x
    rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
    abel
  refine ⟨hcanon.1, hu_norm, ⟨‖x - p‖, hnorm, ?_⟩⟩
  change IsUniqueMetricProjection S (p + ‖x - p‖ • u) p
  rw [hcenter]
  refine ⟨hcanon, ?_⟩
  intro q hq
  exact hreach.unique_nearest hxτ hq hcanon

/-- Substep 2: Federer's exterior-ball theorem for positive-reach sets.

Standard route: a unit proximal normal direction at a point of a set with reach
at least `τ` supports exterior open balls of every radius `< τ`.  This is the
positive-reach exterior-sphere/proximal-normal theorem; it is the only deep
geometric input in this file. -/
theorem federer_exterior_ball_of_reach_proximal_normal
    {d : ℕ} {S : Set (E d)} {τ : ℝ}
    (hreach : HasReachAtLeast S τ)
    {p u : E d} (hu : UnitProximalNormalAt S p u) :
    ∀ {ρ : ℝ}, 0 < ρ → ρ < τ →
      ExteriorBallOnNormalRay S p u ρ := by
  intro ρ hρ_pos hρτ
  rcases hu with ⟨hpS, hu_norm, σ, hσ_pos, hσproj⟩
  have hu_normal : u ∈ FedererNormalConeAt S p :=
    normalRayProjectsTo_direction_mem_federerNormalCone hσ_pos hσproj
  have hproj : NormalRayProjectsTo S p u ρ :=
    federer_normal_cone_realized_by_projection
      (S := S) (τ := τ)
      hreach.isClosed (hreach.hasLocalReachAtLeast hpS)
      hu_normal hu_norm hρ_pos hρτ
  exact normal_ray_projection_to_exterior_ball hu_norm hρ_pos.le hproj

/-- Substep 3: an exterior ball gives the unit-normal quadratic support
inequality at that radius. -/
theorem exterior_ball_to_unit_quadratic_support
    {d : ℕ} {S : Set (E d)} {p u : E d} {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hu_norm : ‖u‖ = 1)
    (hball : ExteriorBallOnNormalRay S p u ρ) :
    UnitQuadraticSupportAtRadius S p u ρ := by
  intro q hqS
  have hdist_sq :
      ρ ^ 2 ≤ ‖q - (p + ρ • u)‖ ^ 2 := by
    have hdist := hball q hqS
    have hsquare := (sq_le_sq₀ hρ_pos.le (dist_nonneg)).2 hdist
    simpa [dist_eq_norm, norm_sub_rev] using hsquare
  have hexpand :
      ‖q - (p + ρ • u)‖ ^ 2 =
        ‖q - p‖ ^ 2 - 2 * ρ * ⟪u, q - p⟫ + ρ ^ 2 := by
    have hvec : q - (p + ρ • u) = (q - p) - ρ • u := by abel
    rw [hvec, norm_sub_sq_real, inner_smul_right, real_inner_comm]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, hu_norm]
    ring
  have hmain : 2 * ρ * ⟪u, q - p⟫ ≤ ‖q - p‖ ^ 2 := by
    nlinarith
  have hmain' : ⟪u, q - p⟫ * (2 * ρ) ≤ ‖q - p‖ ^ 2 := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmain
  have hden_pos : 0 < 2 * ρ := by positivity
  exact (le_div_iff₀ hden_pos).2 hmain'

/-- Substep 4: pass from all radii `< τ` to the endpoint radius `τ`. -/
theorem unit_quadratic_support_limit_to_reach
    {d : ℕ} {S : Set (E d)} {τ : ℝ} {p u : E d}
    (hτ_pos : 0 < τ)
    (hsupport : ∀ {ρ : ℝ}, 0 < ρ → ρ < τ →
      UnitQuadraticSupportAtRadius S p u ρ) :
    UnitQuadraticSupportAtRadius S p u τ := by
  intro q hq
  let w : E d := q - p
  let A : ℝ := ⟪u, w⟫
  let B : ℝ := ‖w‖ ^ 2
  change A ≤ B / (2 * τ)
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    positivity
  by_cases hB_zero : B = 0
  · have hρ_pos : 0 < τ / 2 := by positivity
    have hρ_lt : τ / 2 < τ := by linarith
    have hs := hsupport hρ_pos hρ_lt q hq
    change A ≤ B / (2 * (τ / 2)) at hs
    simpa [B, hB_zero] using hs
  · have hB_pos : 0 < B := lt_of_le_of_ne hB_nonneg (Ne.symm hB_zero)
    by_contra hnot
    have hstrict : B / (2 * τ) < A := lt_of_not_ge hnot
    have hdenτ_pos : 0 < 2 * τ := by positivity
    have hB_div_pos : 0 < B / (2 * τ) := div_pos hB_pos hdenτ_pos
    have hA_pos : 0 < A := lt_trans hB_div_pos hstrict
    let ρ : ℝ := (B / (2 * A) + τ) / 2
    have hdenA_pos : 0 < 2 * A := by positivity
    have hratio_pos : 0 < B / (2 * A) := div_pos hB_pos hdenA_pos
    have hratio_lt : B / (2 * A) < τ := by
      rw [div_lt_iff₀ hdenA_pos]
      have hB_lt : B < A * (2 * τ) := by
        exact (div_lt_iff₀ hdenτ_pos).mp hstrict
      nlinarith
    have hρ_pos : 0 < ρ := by
      dsimp [ρ]
      positivity
    have hρ_lt : ρ < τ := by
      dsimp [ρ]
      nlinarith
    have hs := hsupport hρ_pos hρ_lt q hq
    change A ≤ B / (2 * ρ) at hs
    have hratio_lt_ρ : B / (2 * A) < ρ := by
      dsimp [ρ]
      nlinarith
    have hdenρ_pos : 0 < 2 * ρ := by positivity
    have hB_lt_Aρ : B < A * (2 * ρ) := by
      have hB_lt_ρA : B < ρ * (2 * A) := by
        exact (div_lt_iff₀ hdenA_pos).mp hratio_lt_ρ
      nlinarith
    have hright_lt : B / (2 * ρ) < A := by
      exact (div_lt_iff₀ hdenρ_pos).2 hB_lt_Aρ
    linarith

/-- Substep 5: rescale the unit-normal support estimate to the actual
projection vector.  The zero projection-vector case is included here. -/
theorem rescale_unit_quadratic_support_to_projection_vector
    {d : ℕ} {S : Set (E d)} {τ : ℝ} {x p : E d}
    (_hτ_pos : 0 < τ)
    (hsupport : 0 < ‖x - p‖ →
      UnitQuadraticSupportAtRadius S p
        ((‖x - p‖)⁻¹ • (x - p)) τ) :
    ProjectionVectorQuadraticSupport S τ x p := by
  intro q hq
  by_cases hv_zero : ‖x - p‖ = 0
  · have hv : x - p = 0 := norm_eq_zero.mp hv_zero
    simp [hv]
  · have hv_pos : 0 < ‖x - p‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv_zero)
    have hs := hsupport hv_pos q hq
    have hmul := mul_le_mul_of_nonneg_left hs hv_pos.le
    calc
      ⟪x - p, q - p⟫ =
          ‖x - p‖ *
            ⟪(‖x - p‖)⁻¹ • (x - p), q - p⟫ := by
            rw [real_inner_smul_left]
            field_simp [hv_pos.ne']
      _ ≤ ‖x - p‖ * (‖q - p‖ ^ 2 / (2 * τ)) := hmul
      _ = (‖x - p‖ / (2 * τ)) * ‖q - p‖ ^ 2 := by ring

end Federer

end

/-! ### -/

noncomputable section

open scoped Topology NNReal ENNReal RealInnerProductSpace unitInterval

namespace Federer

open InnerProductGeometry

/-- Federer proximal-normal inequality for positive-reach sets.

Reference route: Federer, "Curvature measures", Theorem 4.8, in the standard
form saying that projection fibers are proximal normals with quadratic support
constant controlled by the reach. -/
theorem federer_reach_proximal_normal_inequality_from_federer_48 :
    ∀ {d : ℕ} {S : Set (E d)} {τ : ℝ}
      (hreach : HasReachAtLeast S τ),
      ReachProximalNormalInequality S τ hreach := by
  intro d S τ hreach x hxτ q hq
  let p : E d := nearestPointOfReach hreach x
  let u : E d := (‖x - p‖)⁻¹ • (x - p)
  have hsupport : ProjectionVectorQuadraticSupport S τ x p := by
    refine rescale_unit_quadratic_support_to_projection_vector
      (S := S) (τ := τ) (x := x) (p := p) hreach.1 ?_
    intro hnorm
    have hunit : UnitProximalNormalAt S p u := by
      simpa [p, u] using
        projection_vector_is_unit_proximal_normal
          (S := S) (τ := τ) hreach (x := x) hxτ hnorm
    have hsupport_lt :
        ∀ {ρ : ℝ}, 0 < ρ → ρ < τ →
          UnitQuadraticSupportAtRadius S p u ρ := by
      intro ρ hρ_pos hρτ
      have hball : ExteriorBallOnNormalRay S p u ρ :=
        federer_exterior_ball_of_reach_proximal_normal
          (S := S) (τ := τ) hreach hunit hρ_pos hρτ
      have hqs : UnitQuadraticSupportAtRadius S p u ρ :=
        exterior_ball_to_unit_quadratic_support
          (S := S) (p := p) (u := u) (ρ := ρ)
          hρ_pos hunit.2.1 hball
      exact hqs
    have hlim : UnitQuadraticSupportAtRadius S p u τ :=
      unit_quadratic_support_limit_to_reach
        (S := S) (τ := τ) (p := p) (u := u) hreach.1 hsupport_lt
    simpa [u] using hlim
  simpa [ReachProximalNormalInequality, ProjectionVectorQuadraticSupport, p]
    using hsupport q hq

/-- Checked Hilbert-space algebra: Federer's proximal-normal inequality implies
the Lipschitz estimate for the reach projection on closed distance sublevels. -/
theorem federer_projection_lipschitz_of_proximal_normal
    {d : ℕ} {S : Set (E d)} {τ r : ℝ}
    (_hr_nonneg : 0 ≤ r) (hr_lt : r < τ)
    (hreach : HasReachAtLeast S τ)
    (hprox : ReachProximalNormalInequality S τ hreach) :
    ∀ x : E d, Metric.infDist x S ≤ r →
      ∀ y : E d, Metric.infDist y S ≤ r →
        dist (nearestPointOfReach hreach x)
            (nearestPointOfReach hreach y) ≤
          (τ / (τ - r)) * dist x y := by
  have hτ : 0 < τ := hreach.1
  intro x hx_le y hy_le
  let p : E d := nearestPointOfReach hreach x
  let q : E d := nearestPointOfReach hreach y
  let dvec : E d := p - q
  let ax : E d := x - p
  let byv : E d := y - q
  have hxτ : Metric.infDist x S < τ := lt_of_le_of_lt hx_le hr_lt
  have hyτ : Metric.infDist y S < τ := lt_of_le_of_lt hy_le hr_lt
  have hpS : p ∈ S := by
    simpa [p] using nearestPointOfReach_mem hreach hxτ
  have hqS : q ∈ S := by
    simpa [q] using nearestPointOfReach_mem hreach hyτ
  have hax_norm : ‖ax‖ = Metric.infDist x S := by
    simpa [ax, p] using nearestPointOfReach_norm_eq_infDist hreach hxτ
  have hby_norm : ‖byv‖ = Metric.infDist y S := by
    simpa [byv, q] using nearestPointOfReach_norm_eq_infDist hreach hyτ
  have hax_le : ‖ax‖ ≤ r := by
    simpa [hax_norm] using hx_le
  have hby_le : ‖byv‖ ≤ r := by
    simpa [hby_norm] using hy_le
  have hden_pos : 0 < 2 * τ := by positivity
  have hD_sq_nonneg : 0 ≤ ‖dvec‖ ^ 2 := sq_nonneg _
  have hprox_x := hprox hxτ hqS
  have hprox_y := hprox hyτ hpS
  have hcoef_ax :
      (‖ax‖ / (2 * τ)) * ‖dvec‖ ^ 2 ≤
        (r / (2 * τ)) * ‖dvec‖ ^ 2 := by
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hax_le hden_pos.le) hD_sq_nonneg
  have hcoef_by :
      (‖byv‖ / (2 * τ)) * ‖dvec‖ ^ 2 ≤
        (r / (2 * τ)) * ‖dvec‖ ^ 2 := by
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hby_le hden_pos.le) hD_sq_nonneg
  have hda_lower :
      -(r / (2 * τ) * ‖dvec‖ ^ 2) ≤ ⟪dvec, ax⟫ := by
    have hx_raw :
        ⟪ax, -dvec⟫ ≤ (‖ax‖ / (2 * τ)) * ‖dvec‖ ^ 2 := by
      simpa [p, q, dvec, ax, norm_sub_rev] using hprox_x
    have hx' :
        -⟪dvec, ax⟫ ≤ (‖ax‖ / (2 * τ)) * ‖dvec‖ ^ 2 := by
      simpa [real_inner_comm] using hx_raw
    linarith
  have hdb_upper :
      ⟪dvec, byv⟫ ≤ r / (2 * τ) * ‖dvec‖ ^ 2 := by
    have hy' :
        ⟪byv, dvec⟫ ≤ (‖byv‖ / (2 * τ)) * ‖dvec‖ ^ 2 := by
      simpa [p, q, dvec, byv] using hprox_y
    linarith [real_inner_comm dvec byv]
  have hxy_decomp : x - y = dvec + ax - byv := by
    simp [dvec, ax, byv, p, q]
  have hinner_expand :
      ⟪dvec, x - y⟫ = ‖dvec‖ ^ 2 + ⟪dvec, ax⟫ - ⟪dvec, byv⟫ := by
    rw [hxy_decomp]
    simp [inner_add_right, inner_sub_right]
  have hinner_lower :
      (1 - r / τ) * ‖dvec‖ ^ 2 ≤ ⟪dvec, x - y⟫ := by
    rw [hinner_expand]
    have hcoef :
        2 * (r / (2 * τ) * ‖dvec‖ ^ 2) =
          (r / τ) * ‖dvec‖ ^ 2 := by
      field_simp [hτ.ne']
    nlinarith [hda_lower, hdb_upper, hcoef]
  have hinner_upper :
      ⟪dvec, x - y⟫ ≤ ‖dvec‖ * ‖x - y‖ :=
    real_inner_le_norm dvec (x - y)
  have hquad :
      (1 - r / τ) * ‖dvec‖ ^ 2 ≤ ‖dvec‖ * ‖x - y‖ :=
    hinner_lower.trans hinner_upper
  by_cases hD_zero : ‖dvec‖ = 0
  · have hpq : p = q := by
      exact sub_eq_zero.mp (norm_eq_zero.mp hD_zero)
    have hτ_sub_pos : 0 < τ - r := by linarith
    have hnonneg : 0 ≤ (τ / (τ - r)) * dist x y := by positivity
    simpa [p, q, hpq, dist_self] using hnonneg
  · have hD_pos : 0 < ‖dvec‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hD_zero)
    have hlin : (1 - r / τ) * ‖dvec‖ ≤ ‖x - y‖ := by
      have hdiv := div_le_div_of_nonneg_right hquad hD_pos.le
      have hleft :
          ((1 - r / τ) * ‖dvec‖ ^ 2) / ‖dvec‖ =
            (1 - r / τ) * ‖dvec‖ := by
        field_simp [hD_pos.ne']
      have hright : (‖dvec‖ * ‖x - y‖) / ‖dvec‖ = ‖x - y‖ := by
        field_simp [hD_pos.ne']
      simpa [hleft, hright] using hdiv
    have hD_le : ‖dvec‖ ≤ (τ / (τ - r)) * ‖x - y‖ := by
      have hτ_sub_pos : 0 < τ - r := by linarith
      have hcoef_eq : 1 - r / τ = (τ - r) / τ := by
        field_simp [hτ.ne']
      rw [hcoef_eq] at hlin
      have hlin' : ((τ - r) / τ) * ‖dvec‖ ≤ ‖x - y‖ := hlin
      have hlin_comm : ‖dvec‖ * ((τ - r) / τ) ≤ ‖x - y‖ := by
        simpa [mul_comm] using hlin'
      have hdiv := (le_div_iff₀ (div_pos hτ_sub_pos hτ)).2 hlin_comm
      calc
        ‖dvec‖ ≤ ‖x - y‖ / ((τ - r) / τ) := hdiv
        _ = (τ / (τ - r)) * ‖x - y‖ := by
          field_simp [hτ.ne', hτ_sub_pos.ne']
    simpa [p, q, dvec, dist_eq_norm] using hD_le

/-- Federer projection Lipschitz estimate on closed distance sublevels.

Reference route: Federer, "Curvature measures", Theorem 4.8(8), as restated
by Lieutier--Wintraecken, Lemma 12. -/
theorem federer_projection_lipschitz_on_closed_sublevel_from_proximal_normal :
    ∀ {d : ℕ} {S : Set (E d)} {τ r : ℝ}
      (_ : 0 ≤ r) (_ : r < τ)
      (hreach : HasReachAtLeast S τ),
      ∀ x : E d, Metric.infDist x S ≤ r →
        ∀ y : E d, Metric.infDist y S ≤ r →
          dist (nearestPointOfReach hreach x)
              (nearestPointOfReach hreach y) ≤
            (τ / (τ - r)) * dist x y := by
  intro d S τ r hr_nonneg hr_lt hreach
  exact federer_projection_lipschitz_of_proximal_normal
    hr_nonneg hr_lt hreach
    (federer_reach_proximal_normal_inequality_from_federer_48 hreach)

/-- Orthogonal projection onto a linear subspace, viewed as an ambient
continuous linear endomorphism. -/
noncomputable def orthogonalProjectionOperator
    {d : ℕ} (T : Submodule ℝ (E d)) : E d →L[ℝ] E d :=
  T.subtypeL.comp T.orthogonalProjectionOnto

lemma orthogonalProjectionOperator_apply_mem
    {d : ℕ} {T : Submodule ℝ (E d)} {v : E d} :
    orthogonalProjectionOperator T v ∈ T := by
  change ((T.orthogonalProjectionOnto v : T) : E d) ∈ T
  exact (T.orthogonalProjectionOnto v).2

lemma orthogonalProjectionOperator_eq_self_of_mem
    {d : ℕ} {T : Submodule ℝ (E d)} {v : E d}
    (hv : v ∈ T) :
    orthogonalProjectionOperator T v = v := by
  change T.starProjection v = v
  exact T.starProjection_eq_self_iff.mpr hv

lemma orthogonalProjectionOperator_idem_apply
    {d : ℕ} {T : Submodule ℝ (E d)} {v : E d} :
    orthogonalProjectionOperator T (orthogonalProjectionOperator T v) =
      orthogonalProjectionOperator T v := by
  exact
    orthogonalProjectionOperator_eq_self_of_mem
      (orthogonalProjectionOperator_apply_mem (T := T) (v := v))

lemma orthogonalProjectionOperator_comp_self
    {d : ℕ} {T : Submodule ℝ (E d)} :
    (orthogonalProjectionOperator T).comp (orthogonalProjectionOperator T) =
      orthogonalProjectionOperator T := by
  apply ContinuousLinearMap.ext
  intro v
  exact orthogonalProjectionOperator_idem_apply (T := T) (v := v)

/-- `P` is the orthogonal projection onto Federer's tangent cone at `p`.

This is the project-local tangent-space interface: it is what
`Basin.ReachTangentData` provides and what the frame's tangent projector field
is built from. -/
def OrthogonalProjectionOntoFedererTangentCone
    {d : ℕ} (S : Set (E d)) (p : E d)
    (P : E d →L[ℝ] E d) : Prop :=
  ∃ T : Submodule ℝ (E d),
    (∀ v : E d, FedererTangentConeAt S p v ↔ v ∈ T) ∧
      P = orthogonalProjectionOperator T

/-- The tangent subspace selected by a proof that an operator is the
orthogonal projection onto Federer's tangent cone. -/
noncomputable def tangentSubspaceOfOrthogonalProjection
    {d : ℕ} {S : Set (E d)} {p : E d} {P : E d →L[ℝ] E d}
    (hP : OrthogonalProjectionOntoFedererTangentCone S p P) :
    Submodule ℝ (E d) :=
  Classical.choose hP

lemma tangentSubspaceOfOrthogonalProjection_projection_eq
    {d : ℕ} {S : Set (E d)} {p : E d} {P : E d →L[ℝ] E d}
    (hP : OrthogonalProjectionOntoFedererTangentCone S p P) :
    P =
      orthogonalProjectionOperator
        (tangentSubspaceOfOrthogonalProjection hP) :=
  (Classical.choose_spec hP).2

lemma OrthogonalProjectionOntoFedererTangentCone.comp_self
    {d : ℕ} {S : Set (E d)} {p : E d} {P : E d →L[ℝ] E d}
    (hP : OrthogonalProjectionOntoFedererTangentCone S p P) :
    P.comp P = P := by
  rw [tangentSubspaceOfOrthogonalProjection_projection_eq hP]
  exact orthogonalProjectionOperator_comp_self

lemma OrthogonalProjectionOntoFedererTangentCone.idem_apply
    {d : ℕ} {S : Set (E d)} {p v : E d} {P : E d →L[ℝ] E d}
    (hP : OrthogonalProjectionOntoFedererTangentCone S p P) :
    P (P v) = P v := by
  exact congrFun (congrArg DFunLike.coe hP.comp_self) v

namespace FixedUnitNormalDirection

end FixedUnitNormalDirection

end Federer

end

/-! ### -/

noncomputable section

open scoped Topology NNReal ENNReal RealInnerProductSpace unitInterval

namespace Federer

open InnerProductGeometry

end Federer

end

end Basin
