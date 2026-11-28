import Basin.Scheme
import Basin.GWArith

/-!
# the three classical reach estimates, and the curvature error

`ReachFrame S τ ω` bundles a nearest-point projection `proj` and a tangent
projector field `tang` on a set `S` of reach at least `τ`, together with the
three classical facts used by this development:

* `(R1)` Federer's proximal-normal inequality: the chord `q - p` between two
  points of `S` is normal-to-`T_pS` only to second order,
  `‖P_p^⊥(q-p)‖ ≤ ‖q-p‖²/(2τ)` — proved here in `Basin/Reach.lean` from
  `HasReachAtLeast`; cf. Federer 1959, Thm 4.18(2);
* `(R2)` tangent-space variation, `‖P_p - P_q‖ ≤ ‖p-q‖/τ` — not a field of
  the frame: it is proved from the reach in `Basin/TangVarSharp.lean` and
  passed to `norm_curvErr_le_proj` and `norm_curvErr_le_lip` as `hvar`;
* `(R3)` `proj` is `τ/(τ-r)`-Lipschitz on the tube `Sʳ`, `r ≤ τ/2` — proved here
  in `Basin/Reach.lean` from (R1); cf. Federer 1959, Thm 4.8(8).  At `r = τ/2`
  this is the familiar constant `2`, but this development uses it at the radius
  the iterates actually occupy.

None of these mentions a chart, a derivative of the projection, a second
fundamental form, or the dimension.  This is the entire geometric input of
this development, and it is what replaces the quantitative `C^{1,1}` projection theory.

The two theorems of this file, `ReachFrame.norm_curvErr_le_proj` and its
Lipschitz form `ReachFrame.norm_curvErr_le_lip`, are the paper's
Lemma 4 (curvature error).
-/

noncomputable section

open scoped Topology NNReal

namespace Basin

variable {d : ℕ}

/-- The working tube `{x : dist(x,S) < ω/2}`.  Its radius `ω/2` is **not** tied
to the reach: `ω` is the width of the region on which the analytic hypotheses
(A2)–(A4) are assumed, and it may be far smaller than the reach `τ`. -/
def halfTube (S : Set (E d)) (ω : ℝ) : Set (E d) := openMetricTube S (ω / 2)

/-- A nearest-point projection together with a tangent projector field on a set
of reach at least `τ`, satisfying the three classical reach estimates, on a
working tube of width `ω ≤ τ`.

The two scales are independent on purpose.  `τ` is the reach, and it is the
scale at which the geometry (R1)–(R3) is quantified; `ω` is the width of the
tube on which the *analysis* happens, i.e. the paper's `U = S^{d₀}` up to the
factor `2`.  Tying them together — as a single parameter would — charges the
reach budget `14500 r ≤ a'τ` at the domain scale, which is what forces a large
domain entry in the radius. -/
structure ReachFrame (S : Set (E d)) (τ ω : ℝ) where
  /-- the nearest-point projection, defined on the working tube -/
  proj : E d → E d
  /-- the orthogonal projector onto the tangent space, at points of `S` -/
  tang : E d → (E d →L[ℝ] E d)
  /-- positivity of the reach -/
  tau_pos : 0 < τ
  /-- positivity of the working width -/
  om_pos : 0 < ω
  /-- the working tube sits inside the reach tube -/
  om_le : ω ≤ τ
  /-- the projection lands in `S` -/
  proj_mem : ∀ x ∈ halfTube S ω, proj x ∈ S
  /-- the normal residual is annihilated by the tangent projector at its base
  point; this is the identity `P_n e_n = 0` that makes the affine surrogate
  exact -/
  tang_normal : ∀ x ∈ halfTube S ω, tang (proj x) (x - proj x) = 0
  /-- **(R1)** Federer's proximal-normal inequality -/
  chord_normal : ∀ p ∈ S, ∀ q ∈ S,
    ‖(q - p) - tang p (q - p)‖ ≤ ‖q - p‖ ^ 2 / (2 * τ)
  /-- **(R3)** Federer's projection estimate, at *every* radius: on the closed
  tube `{dist(·,S) ≤ r}` with `r ≤ ω/2` the projection is `τ/(τ-r)`-Lipschitz.
  At `r = τ/2` this would be the familiar constant `2`, but the iterates live in
  a tube of radius `O(τ/14500)`, where the constant is `1 + O(10⁻³)`; that is
  the whole source of the factor `3.6` between the geometry-derived budget
  constant and the paper's `C_E`. -/
  proj_lip_on : ∀ r : ℝ, 0 ≤ r → r ≤ ω / 2 →
    ∀ x : E d, Metric.infDist x S ≤ r → ∀ y : E d, Metric.infDist y S ≤ r →
      ‖proj x - proj y‖ ≤ (τ / (τ - r)) * ‖x - y‖
  /-- `tang p` is self-adjoint.  Definitional for an orthogonal projector; needed
  to move `⟪g, P e⟫` to `⟪P g, e⟫` in the frozen step. -/
  tang_selfadj : ∀ p ∈ S, ∀ u v : E d,
    @inner ℝ _ _ (tang p u) v = @inner ℝ _ _ u (tang p v)
  /-- `tang p` is idempotent.  Definitional for a projector. -/
  tang_idem : ∀ p ∈ S, ∀ u : E d, tang p (tang p u) = tang p u
  /-- `proj` realizes the distance to `S`.  Definitional for a *nearest-point*
  projection; needed for `‖e_{n+1}‖ ≤ ‖e_n‖ + ‖h_n‖` and for the coercivity
  interface. -/
  proj_dist : ∀ x ∈ halfTube S ω, ‖x - proj x‖ = Metric.infDist x S

namespace ReachFrame

variable {S : Set (E d)} {τ ω : ℝ} (G : ReachFrame S τ ω)

/-- The normal residual `e = x - proj x`. -/
def nres (x : E d) : E d := x - G.proj x

/-- Pythagoras for the tangent projector: this is the `hP_ortho` interface that
the existing coercivity development consumes. -/
theorem tang_ortho {p : E d} (hp : p ∈ S) (v : E d) :
    ‖v‖ ^ 2 = ‖G.tang p v‖ ^ 2 + ‖v - G.tang p v‖ ^ 2 :=
  pythagorean_proj (G.tang p) (G.tang_selfadj p hp) (G.tang_idem p hp) v

/-- The normal residual has length exactly `dist(x, S)`. -/
theorem norm_nres_eq (x : E d) (hx : x ∈ halfTube S ω) :
    ‖G.nres x‖ = Metric.infDist x S :=
  G.proj_dist x hx

/-- `x ↦ dist(x,S)` is 1-Lipschitz, so the normal residual grows by at most the
step length.  This is what gives `K_e + K_h·a'` rather than `K_e + 3K_h·a'`. -/
theorem norm_nres_le_add (x y : E d) (hx : x ∈ halfTube S ω) (hy : y ∈ halfTube S ω) :
    ‖G.nres y‖ ≤ ‖G.nres x‖ + ‖y - x‖ := by
  rw [G.norm_nres_eq x hx, G.norm_nres_eq y hy]
  have h := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := S)
  rw [dist_eq_norm] at h
  exact h

/-- The curvature error of a step from `x` to `y`:
`ξ = e_y - e_x - P_{proj x}^⊥ (y - x)`. -/
def curvErr (x y : E d) : E d :=
  G.nres y - G.nres x - ((y - x) - G.tang (G.proj x) (y - x))

/-- **The algebraic identity behind Lemma 4.**
`ξ = (P_p - P_{p'}) e' - (Δ - P_p Δ)` with `Δ = p' - p`, `p = proj x`,
`p' = proj y`.  This uses only `P_p e_x = 0` and `P_{p'} e_y = 0`. -/
theorem curvErr_eq (x y : E d) (hx : x ∈ halfTube S ω) (hy : y ∈ halfTube S ω) :
    G.curvErr x y =
      (G.tang (G.proj x) - G.tang (G.proj y)) (G.nres y)
        - ((G.proj y - G.proj x) - G.tang (G.proj x) (G.proj y - G.proj x)) := by
  have hxn : G.tang (G.proj x) (G.nres x) = 0 := G.tang_normal x hx
  have hyn : G.tang (G.proj y) (G.nres y) = 0 := G.tang_normal y hy
  have hsplit : y - x = (G.nres y - G.nres x) + (G.proj y - G.proj x) := by
    simp only [nres]; abel
  simp only [curvErr, sub_apply]
  rw [hsplit, map_add]
  rw [show G.tang (G.proj x) (G.nres y - G.nres x)
        = G.tang (G.proj x) (G.nres y) - G.tang (G.proj x) (G.nres x) from
      map_sub _ _ _, hxn]
  rw [hyn]
  abel

/-- **Lemma 4 (curvature error).**  With `Δπ = proj y - proj x`,
`‖ξ‖ ≤ ‖Δπ‖·‖e_y‖/τ + ‖Δπ‖²/(2τ)`. -/
theorem norm_curvErr_le_proj
    (hvar : ∀ p ∈ S, ∀ q ∈ S, ‖p - q‖ < ω → ‖G.tang p - G.tang q‖ ≤ ‖p - q‖ / τ) (x y : E d)
    (hx : x ∈ halfTube S ω) (hy : y ∈ halfTube S ω)
    (hclose : ‖G.proj y - G.proj x‖ < ω) :
    ‖G.curvErr x y‖ ≤
      ‖G.proj y - G.proj x‖ / τ * ‖G.nres y‖
        + ‖G.proj y - G.proj x‖ ^ 2 / (2 * τ) := by
  rw [G.curvErr_eq x y hx hy]
  refine le_trans (norm_sub_le _ _) (add_le_add ?_ ?_)
  · -- (R2) applied to the frame change, then the operator-norm bound
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    have hvarpq : ‖G.tang (G.proj x) - G.tang (G.proj y)‖
        ≤ ‖G.proj x - G.proj y‖ / τ :=
      hvar _ (G.proj_mem x hx) _ (G.proj_mem y hy) (by rwa [norm_sub_rev])
    have hsymm : ‖G.proj x - G.proj y‖ = ‖G.proj y - G.proj x‖ := norm_sub_rev _ _
    rw [hsymm] at hvarpq
    exact mul_le_mul_of_nonneg_right hvarpq (norm_nonneg _)
  · -- (R1) applied to the chord between the two projections
    exact G.chord_normal _ (G.proj_mem x hx) _ (G.proj_mem y hy)

/-- **Lemma 4, in the form used by the assembly.**  With any Lipschitz constant
`L_π` for the projection valid between the two points,
`‖ξ‖ ≤ (L_π/τ)‖h‖‖e_y‖ + (L_π²/(2τ))‖h‖²`.

Only this step of Lemma 4 is lossy: the common core `norm_curvErr_le_proj` is
already sharp, and the loss is exactly the size of `L_π`. -/
theorem norm_curvErr_le_lip {Lpi : ℝ}
    (hvar : ∀ p ∈ S, ∀ q ∈ S, ‖p - q‖ < ω → ‖G.tang p - G.tang q‖ ≤ ‖p - q‖ / τ) (x y : E d)
    (hx : x ∈ halfTube S ω) (hy : y ∈ halfTube S ω)
    (hlip : ‖G.proj y - G.proj x‖ ≤ Lpi * ‖y - x‖)
    (hclose : ‖G.proj y - G.proj x‖ < ω) :
    ‖G.curvErr x y‖ ≤
      Lpi / τ * ‖y - x‖ * ‖G.nres y‖ + Lpi ^ 2 / (2 * τ) * ‖y - x‖ ^ 2 := by
  have hτ : 0 < τ := G.tau_pos
  have hω : 0 < ω := G.om_pos
  have hωτ : ω ≤ τ := G.om_le
  have hnn : 0 ≤ ‖G.proj y - G.proj x‖ := norm_nonneg _
  refine le_trans (G.norm_curvErr_le_proj hvar x y hx hy hclose) ?_
  have h1 : ‖G.proj y - G.proj x‖ / τ * ‖G.nres y‖
      ≤ Lpi / τ * ‖y - x‖ * ‖G.nres y‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [div_le_iff₀ hτ]
    have : Lpi / τ * ‖y - x‖ * τ = Lpi * ‖y - x‖ := by field_simp
    rw [this]; exact hlip
  have h2 : ‖G.proj y - G.proj x‖ ^ 2 / (2 * τ)
      ≤ Lpi ^ 2 / (2 * τ) * ‖y - x‖ ^ 2 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 2 * τ)]
    have hsq : ‖G.proj y - G.proj x‖ ^ 2 ≤ (Lpi * ‖y - x‖) ^ 2 :=
      pow_le_pow_left₀ hnn hlip 2
    have hrw : Lpi ^ 2 / (2 * τ) * ‖y - x‖ ^ 2 * (2 * τ)
        = Lpi ^ 2 * ‖y - x‖ ^ 2 := by field_simp
    rw [hrw]
    nlinarith [hsq]
  linarith

end ReachFrame

end Basin

end
