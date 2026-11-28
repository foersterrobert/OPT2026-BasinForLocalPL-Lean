/-
Copyright (c) 2026 the authors of the accompanying paper. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The authors of the accompanying paper
-/
import Basin.TangVarSharp
import Basin.PaperTheorem
import Basin.ReachInstance
import Basin.Theorem

/-!
# Theorem 1, stated from `HasReachAtLeast`

`Basin.basin_theorem_exp_frame` takes a `ReachFrame` — the packaged geometry of
the minimizer set — together with the frame-rotation bound (R2).
`Basin.reachFrame` builds the frame from `HasReachAtLeast S τ`, the *definition*
of reach, and `Basin.reachTangentData_of_pl` builds its tangent data from
(A2)–(A4); `Basin.norm_tang_sub_le_sharp` supplies (R2), from the reach itself
and the crude bound that `Basin.tang_var_of_pl` derives from (A2)–(A4).

**Nothing is assumed.**  Every hypothesis of `Basin.basin_theorem` is (A1)–(A4),
the setting, the parameter tuning or the radius (3).  (R1) and (R3) are proved
from `HasReachAtLeast`; (R2) is proved *from the reach itself*, with the
constant exactly `1`, by `Basin.norm_tang_sub_le_sharp` — Lieutier–Wintraecken's
tangent-variation bound composed with Boissonnat–Lieutier–Wintraecken's metric
characterization of the reach, both built from the ground up.  The crude
Davis–Kahan bound `L_H/μ` of `Basin.tang_var_of_pl` only has to make the chart
of `Basin.Chart` exist.  That is why the curvature entry of the radius is
`μ/(84 L_H)` and not `μ/(14500 L_H)`: the scale `μ/L_H` is charged only by the
domain, never by the geometry.
-/

noncomputable section

open scoped NNReal

namespace Basin

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

set_option maxHeartbeats 1000000 in
-- the corollary re-instantiates the whole chain; raise the budget
/-- **The theorem on a single tube.**

Under **(A1)** `reach(S) ≥ τ` (`hreach`), **(A2)** the Polyak–Łojasiewicz
inequality `2μ(f-f⋆) ≤ ‖∇f‖²` on the tube, **(A3)** `hf_diff`, `hf_lip` and
**(A4)** `hLH`, `hHlip`, with the paper's
tuning `η = 1/L`, `a' = √(μ/L)`, `a = a'/√2`, `ρ = (1-a)/(1+a)`, the two entries
of the radius (3) (`L_H ω ≤ μ` and `14500 r ≤ a'τ`) and the paper's *distance*
entry condition `dist(x₀,S) ≤ r`, the Nesterov iterates started at `(x₀,0)`
never leave the tube and satisfy

`f(x_n) - f⋆ ≤ 2·exp(-n/(3√κ))·(f(x₀)-f⋆)`,  `κ = L/μ`.

Nothing about the normal Hessian bound (P2), quadratic growth, strong
aiming, the chord bound (6) or the Lyapunov function appears in the
hypotheses: all five are derived, by `Basin.normalhess_of_pl`,
`Basin.growth_of_hess`, `Basin.aiming_of_hess`, `Basin.chord_lower_of_hess`
and `Basin.lyap_zero_le_of_dist` respectively. -/
theorem basin_theorem_tube
    (hreach : HasReachAtLeast S τ)
    {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {L : ℝ≥0}
    {η ρ Lc SL μ LH ap r kap : ℝ} {x₀ : E d}
    -- ## the parameter tuning
    (hLcL : Lc = (L : ℝ)) (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL)
    (hetaLc : η * Lc = 1) (hmu : 0 < μ) (hmuLc : μ ≤ Lc)
    -- ## the condition number
    (hkap : kap = Lc / μ)
    (hapdef : ap = Real.sqrt (μ * η)) (hap1 : ap ≤ 1)
    (hrho : ρ = (1 - ap / Real.sqrt 2) / (1 + ap / Real.sqrt 2))
    -- ## the setting: `S = argmin f`, `f⋆ = inf f > -∞`
    (hS : S = argminSet f) (hbdd : BddBelow (Set.range f))
    -- ## (A3): `∇f` is `L`-Lipschitz on `U = halfTube S ω`
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    -- ## `f` is `C²` on `U`, with Hessian `H`
    (hHess : ∀ x ∈ halfTube S ω, HasFDerivAt (gradient f) (H x) x)
    -- ## (A2), through (P1)–(P2): the Polyak–Łojasiewicz inequality on `U`
    (hPL : ∀ x ∈ halfTube S ω, 2 * μ * (f x - fStar f) ≤ ‖gradient f x‖ ^ 2)
    -- ## (A4): `∇²f` is `L_H`-Lipschitz on `U`
    (hLH : 0 ≤ LH)
    (hHlip : ∀ x ∈ halfTube S ω, ∀ z ∈ halfTube S ω,
      ‖H x - H z‖ ≤ LH * ‖x - z‖)
    -- ## the working tube `S^{ω/2}` sits well inside the reach tube
    (hω : 0 < ω) (hωτ : 64 * ω ≤ τ)
    -- ## the radius: curvature `L_H ω ≤ μ`, domain `84 r ≤ a'ω`, reach `14500 r ≤ a'τ`
    (hcurv : LH * ω ≤ μ)
    (hr : 0 ≤ r) (hrad : 14500 * r ≤ ap * τ) (hdomrad : 84 * r ≤ ap * ω)
    -- ## the entry condition, in the paper's form: `dist(x₀,S) ≤ r`
    (hx₀ : x₀ ∈ halfTube S ω)
    (hdist : Metric.infDist x₀ S ≤ r) :
    ∀ n : ℕ,
      (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x ∈ halfTube S ω ∧
      look f η ρ (⟨x₀, 0⟩ : NesterovState d) n ∈ halfTube S ω ∧
      f (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x - fStar f
        ≤ 2 * Real.exp (-(n : ℝ) / (3 * Real.sqrt kap)) * (f x₀ - fStar f) := by
  have hL : 0 < (L : ℝ) := hLcL ▸ hLc
  have hτ : 0 < τ := hreach.1
  have hωτ' : ω ≤ τ := by linarith
  set hdata : ReachTangentData S τ :=
    reachTangentData_of_pl hω hS hbdd hf_diff hHess hHlip hmu hPL
    with hdatadef
  set G : ReachFrame S τ ω := reachFrame hreach hdata hω hωτ' with hGdef
  -- **(R2), crude.**  Davis–Kahan, `‖P_p - P_q‖ ≤ (L_H/μ)‖p-q‖`; used only to
  -- make the chart of `Basin/Chart.lean` exist
  have hspec : ∀ p ∈ S,
      Federer.OrthogonalProjectionOntoFedererTangentCone S p (G.tang p) := by
    intro p hp
    rw [hGdef, reachFrame_tang]
    exact reachTang_spec (hdata.tangent_exists p hp)
  have hvar0 : ∀ p ∈ S, ∀ q ∈ S, ‖G.tang p - G.tang q‖ ≤ LH / μ * ‖p - q‖ :=
    tang_var_of_pl G hspec hS hbdd hf_diff hHess hLH hHlip hmu hPL
  have hα : (0:ℝ) ≤ LH / μ := by positivity
  -- **(R2), sharp.**  `‖P_p - P_q‖ ≤ ‖p-q‖/τ`, with the constant exactly `1`:
  -- Lieutier–Wintraecken's tangent-variation bound composed with
  -- Boissonnat–Lieutier–Wintraecken's metric characterization of the reach,
  -- both proved from the ground up in `Basin/TangVarSharp.lean`.  No cushion is
  -- needed, so the frame is read at the *true* reach `τ`.
  have hvar : ∀ p ∈ S, ∀ q ∈ S, ‖p - q‖ < ω →
      ‖G.tang p - G.tang q‖ ≤ ‖p - q‖ / τ := by
    intro p hp q hq hpq
    have hqp : ‖q - p‖ = ‖p - q‖ := norm_sub_rev _ _
    have hhalf : ‖q - p‖ ≤ τ / 2 := by rw [hqp]; linarith [hωτ, hpq]
    have hmain := norm_tang_sub_le_sharp G hreach.toProjectionC11 hα hvar0 hp hq hhalf
    rwa [hqp] at hmain
  exact basin_theorem_exp_frame G
    hLcL hLc hSL hSLpos hetaLc hmu hmuLc hkap hapdef hap1 hrho hS hbdd hf_diff
    hf_lip hHess hPL hLH hHlip hcurv hspec hvar hr hrad hdomrad hx₀ hdist

/-! ## Theorem 1, in the paper's own symbols

`basin_theorem_tube` runs the geometry, the analytic hypotheses and the budget
on a single tube.  The paper instead names the three length scales separately —
the domain `d₀` of `U = S^{d₀}`, the curvature scale `μ/L_H` and the reach `τ₀`
— and asks only that the start be within

`r⋆ = (1/√κ)·min{d₀/42, μ/(84 L_H), τ₀/14500}`

of `S`.  Taking the tube to be `S^{ω/2}` with `ω = 84R` and `R = √κ·r⋆` turns
one into the other: the three entries of `r⋆` *are* the three conditions
`42R ≤ d₀`, `84 L_H R ≤ μ` and `14500R ≤ τ₀`, and they give in turn `ω/2 ≤ d₀`
(the tube sits inside `U`), `L_H ω ≤ μ` (the curvature entry) and `64ω ≤ τ₀`
(the tube sits well inside the reach tube, which is what the chart of
`Basin.GraphChart` needs).  The entry radius is then `84 r ≤ a'ω` and
`14500 r ≤ a'τ₀`. -/

set_option maxHeartbeats 1000000 in
-- `reachFrame` unfolds a ten-field structure; raise the budget
/-- **Theorem 1.**

Let `f` be `C²` with `S = argmin f`, `f⋆ = inf f`, and `U = S^{d₀}`.  Assume

* **(A1)** `reach(S) ≥ τ₀`;
* **(A2)** `f` is `μ`-PL on `U`: `2μ(f - f⋆) ≤ ‖∇f‖²`;
* **(A3)** `∇f` is `L`-Lipschitz on `U`;
* **(A4)** `∇²f` is `L_H`-Lipschitz on `U`;

and run Nesterov's method in velocity form from `(x₀, 0)` with `η = 1/L`,
`a = 1/√(2κ)`, `ρ = (1-a)/(1+a)`, `κ = L/μ`.  If

`dist(x₀, S) ≤ r⋆ = (1/√κ)·min{d₀/42, μ/(84 L_H), τ₀/14500}`

then for every `n`, `x_n ∈ U`, `x'_n ∈ U` and

`f(x_n) - f⋆ ≤ 2 e^{-n/(3√κ)} (f(x₀) - f⋆)`.

**Nothing else is assumed.**  `S ≠ ∅` and boundedness of `f` below follow from
(A1); the three positive-reach estimates (R1), (R2), (R3), (P1)–(P2) and the
normal Hessian bound are all derived.

The three entries are the three obstructions: the iterates and the auxiliary
points of the descent bound must stay in `U`; the normal Hessian must stay
`⪰ μ̄` on the whole tube, which is what the curvature scale `μ/L_H` buys, in
the form `L_H ω ≤ μ` (`Basin.curvature_budget`); and the nearest-point
projection must be single-valued, with frame rotation and curvature error inside
the contraction budget.  The frame-rotation estimate (R2) is charged to that
last entry and not to the curvature one: `Basin.norm_tang_sub_le_sharp` proves
it at the sharp scale `1/τ₀`, while the crude bound `L_H/μ` of
`Basin.tang_var_of_pl` enters only as the qualitative input that makes the chart
of `Basin.Chart` exist. -/
theorem basin_theorem
    {f : E d → ℝ} {H : E d → (E d →L[ℝ] E d)} {L : ℝ≥0}
    {μ LH τ₀ d₀ κ η a ρ : ℝ} {x₀ : E d}
    -- ## the setting
    (hS : S = argminSet f)
    (hmu : 0 < μ) (hmuL : μ ≤ (L : ℝ)) (hLH : 0 < LH)
    (hτ₀ : 0 < τ₀) (hd₀ : 0 < d₀) (hκ : κ = (L : ℝ) / μ)
    -- ## (A1): `reach(S) ≥ τ₀`
    (hreach : HasReachAtLeast S τ₀)
    -- ## (A2): `f` is `μ`-PL on `U = S^{d₀}`
    (hPL : ∀ x ∈ openMetricTube S d₀,
      2 * μ * (f x - fStar f) ≤ ‖gradient f x‖ ^ 2)
    -- ## (A3): `∇f` is `L`-Lipschitz on `U`
    (hf_diff : DifferentiableOn ℝ f (openMetricTube S d₀))
    (hf_lip : LipschitzOnWith L (gradient f) (openMetricTube S d₀))
    -- ## `f` is `C²` on `U`, with Hessian `H`, and (A4)
    (hHess : ∀ x ∈ openMetricTube S d₀, HasFDerivAt (gradient f) (H x) x)
    (hHlip : ∀ x ∈ openMetricTube S d₀, ∀ z ∈ openMetricTube S d₀,
      ‖H x - H z‖ ≤ LH * ‖x - z‖)
    -- ## the algorithm
    (hη : η = 1 / (L : ℝ)) (ha : a = 1 / Real.sqrt (2 * κ))
    (hρ : ρ = (1 - a) / (1 + a))
    -- ## the radius (3)
    (hdist : Metric.infDist x₀ S
      ≤ min (d₀ / 42) (min (μ / (84 * LH)) (τ₀ / 14500)) / Real.sqrt κ) :
    ∀ n : ℕ,
      (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x
        ∈ openMetricTube S d₀ ∧
      look f η ρ (⟨x₀, 0⟩ : NesterovState d) n ∈ openMetricTube S d₀ ∧
      f (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x - fStar f
        ≤ 2 * Real.exp (-(n : ℝ) / (3 * Real.sqrt κ)) * (f x₀ - fStar f) := by
  ---- basic positivity ------------------------------------------------------
  have hL : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le hmu hmuL
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : 1 ≤ κ := by rw [hκ, le_div_iff₀ hmu]; linarith
  have hsκ : 1 ≤ Real.sqrt κ := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hκ1
  have hsκ0 : 0 < Real.sqrt κ := by linarith
  ---- the entry radius, and the working tube `U' = S^{42R}` ----------------
  set ρ₀ : ℝ := min (d₀ / 42) (min (μ / (84 * LH)) (τ₀ / 14500)) with hρ₀def
  have hρ₀d : ρ₀ ≤ d₀ / 42 := min_le_left _ _
  have hρ₀c : ρ₀ ≤ μ / (84 * LH) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ₀τ : ρ₀ ≤ τ₀ / 14500 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hρ₀0 : 0 < ρ₀ :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  -- the three entries of the radius (3) *are* the three conditions
  have h145 : 14500 * ρ₀ ≤ τ₀ := by linarith
  have h84c : 84 * LH * ρ₀ ≤ μ := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 84 * LH)).mp hρ₀c
    linarith
  have h42d : 42 * ρ₀ ≤ d₀ := by linarith
  -- the working tube is `S^{ω/2} = S^{42ρ₀}`; no separate width is needed
  set ω : ℝ := 84 * ρ₀ with hωdef
  have hω0 : 0 < ω := by rw [hωdef]; positivity
  have hωτ : 64 * ω ≤ τ₀ := by rw [hωdef]; linarith
  have hcurv : LH * ω ≤ μ := by rw [hωdef]; linarith
  ---- `S` is nonempty, hence `f` is bounded below ---------------------------
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : Metric.infDist (0 : E d) S < τ₀ := by
      rw [hemp, Metric.infDist_empty]; exact hτ₀
    obtain ⟨p, hp, -⟩ := hreach.2 0 h0
    rw [hemp] at hp
    exact hp.1
  have hbdd : BddBelow (Set.range f) := by
    obtain ⟨p, hp⟩ := hSne
    rw [hS] at hp
    exact ⟨f p, by rintro _ ⟨y, rfl⟩; exact hp y⟩
  ---- the tube inclusion `S^{ω/2} ⊆ U` ---------------------------------------
  have hsub : halfTube S ω ⊆ openMetricTube S d₀ := by
    intro x hx
    have hlt : Metric.infDist x S < ω / 2 := hx
    exact lt_of_lt_of_le hlt (by linarith)
  ---- the tuning ------------------------------------------------------------
  set ap : ℝ := Real.sqrt (μ * η) with hapdef
  have hη0 : 0 < η := by rw [hη]; positivity
  have hetaLc : η * (L : ℝ) = 1 := by rw [hη]; field_simp
  have hapsq : ap ^ 2 = μ * η := Real.sq_sqrt (by positivity)
  have hap0 : 0 < ap := Real.sqrt_pos.mpr (by positivity)
  have hap1 : ap ≤ 1 := by
    nlinarith [hapsq, hap0, hη, mul_le_mul_of_nonneg_right hmuL hη0.le, hetaLc]
  have hapκ : ap * Real.sqrt κ = 1 := by
    have h : (ap * Real.sqrt κ) ^ 2 = 1 := by
      rw [mul_pow, hapsq, Real.sq_sqrt hκ0.le, hκ, hη]; field_simp
    nlinarith [h, mul_pos hap0 hsκ0]
  have hs2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2
  have hκne : Real.sqrt κ ≠ 0 := ne_of_gt hsκ0
  have haval : a = ap / Real.sqrt 2 := by
    have h2κ : Real.sqrt (2 * κ) = Real.sqrt 2 * Real.sqrt κ :=
      Real.sqrt_mul (by norm_num) κ
    have hapv : ap = 1 / Real.sqrt κ := by rw [eq_div_iff hκne]; exact hapκ
    rw [ha, h2κ, hapv]; field_simp
  ---- the radius ------------------------------------------------------------
  set r : ℝ := ρ₀ / Real.sqrt κ with hrdef
  have hr : 0 ≤ r := by positivity
  have hrap : r = ap * ρ₀ := by
    have hapv : ap = 1 / Real.sqrt κ := by rw [eq_div_iff hκne]; exact hapκ
    rw [hrdef, hapv]; ring
  have hrad : 14500 * r ≤ ap * τ₀ := by
    rw [hrap]; nlinarith [h145, hap0]
  have hdomrad : 84 * r ≤ ap * ω := by
    rw [hrap, hωdef]; ring_nf; nlinarith [hap0, hρ₀0]
  have hdist' : Metric.infDist x₀ S ≤ r := hdist
  have hx₀ : x₀ ∈ halfTube S ω := by
    have h1 : r ≤ ρ₀ := by
      rw [hrdef, div_le_iff₀ hsκ0]; nlinarith [hρ₀0.le]
    simp only [halfTube, openMetricTube, Set.mem_ofPred_eq]
    linarith [hdist', h1, hρ₀0, hωdef]
  ---- discharge the tube-form theorem ---------------------------------------
  have hmain := basin_theorem_tube (S := S) (τ := τ₀) (ω := ω) (f := f) (H := H)
    (L := L) (η := η) (ρ := ρ) (Lc := (L : ℝ)) (SL := Real.sqrt (L : ℝ)) (μ := μ)
    (LH := LH) (ap := ap) (r := r) (kap := κ) (x₀ := x₀)
    hreach
    rfl hL (Real.sq_sqrt hL.le) (Real.sqrt_pos.mpr hL) hetaLc hmu hmuL hκ
    hapdef hap1 (by rw [hρ, haval])
    hS hbdd
    (hf_diff.mono hsub) (hf_lip.mono hsub)
    (fun x hx => hHess x (hsub hx))
    (fun x hx => hPL x (hsub hx))
    hLH.le
    (fun x hx z hz => hHlip x (hsub hx) z (hsub hz))
    hω0 hωτ hcurv
    hr hrad hdomrad hx₀ hdist'
  exact fun n => ⟨hsub (hmain n).1, hsub (hmain n).2.1, (hmain n).2.2⟩

end Basin

end
