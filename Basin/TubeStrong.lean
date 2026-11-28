import Basin.Coercivity

/-!
# the *strengthened* tube invariant

The natural two-conjunct tube invariant

  `look n ∈ halfTube S ω`  and  a bound on `‖e_n‖`

is exactly what `step_err_bound` consumes.  It is **not** enough to feed
the coercivity lemmas of `Basin/Coercivity.lean`: those additionally need

* the *iterate* `x_n` (not only the look-ahead `x'_n`) in the tube,
* the quarter-tube smallness bounds `‖e‖ < ω/4` at both points, and
* the segment condition `hseg` along `[x_n, x'_n]`.

This file defines the five-conjunct invariant `TubeInvS`, proves that it
propagates (`tubeInvS_step`), that it supplies `hseg` (`seg_mem_of_tubeInvS`),
and that it holds at `n = 0` (`tubeInvS_zero`).  With that, the coercivity
bounds become genuinely unconditional along the trajectory.

The arithmetic is the paper's: the domain entry `84 r ≤ a'ω` and the numeric
bounds `2Kₑ ≤ 20.8`, `K_v ≤ 8.807`, `K_h ≤ 29.25`, `Kₑ' ≤ 39.6` of
`ConstBounds` put the iterate's excursion below `(20.8/84)·ω < ω/4`, the
look-ahead point's below `(39.6/84)·ω < ω/2`, and the descent segment's below
`((20.8+8.807)/84)·ω < ω/2`.
-/

noncomputable section

open scoped NNReal

namespace Basin

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

/-! ## Staying in the half-tube -/

/-- One step cannot leave the half-tube if the step plus the current normal
residual is shorter than `ω/2`. -/
theorem halfTube_step (G : ReachFrame S τ ω) {x y : E d} (hx : x ∈ halfTube S ω)
    (h : ‖y - x‖ + ‖G.nres x‖ < ω / 2) : y ∈ halfTube S ω := by
  have hpS : G.proj x ∈ S := G.proj_mem x hx
  have h1 : Metric.infDist y S ≤ dist y (G.proj x) :=
    Metric.infDist_le_dist_of_mem hpS
  have h2 : dist y (G.proj x) ≤ ‖y - x‖ + ‖G.nres x‖ := by
    rw [dist_eq_norm]
    calc ‖y - G.proj x‖ = ‖(y - x) + (x - G.proj x)‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖x - G.proj x‖ := norm_add_le _ _
      _ = ‖y - x‖ + ‖G.nres x‖ := by rw [ReachFrame.nres]
  exact lt_of_le_of_lt (le_trans h1 h2) h

/-! ## Two constant comparisons -/

/-! ## The budget arithmetic -/

/-! ## The domain entry

The tube bounds are read off a **domain entry** separate from the reach budget
`r·C_E ≤ θaτ`, so that the width of the working tube is not tied to the reach.
Every theorem below takes it in the paper's form

`hdom :  84·r ≤ a'·ω`,

`ω` being the width of the working tube.  Everything the invariant needs
follows from it. -/

/-! ## Two square-root identities -/

/-- `√η·√Λ = √(Λ/L)` when `ηL = 1`. -/
theorem sqrt_eta_mul_sqrt {η Lc Ln : ℝ} (hLc : 0 < Lc) (hetaLc : η * Lc = 1)
    (_hLn : 0 ≤ Ln) : Real.sqrt η * Real.sqrt Ln = Real.sqrt (Ln / Lc) := by
  have hη : η = 1 / Lc := by rw [eq_div_iff hLc.ne']; exact hetaLc
  rw [← Real.sqrt_mul (by rw [hη]; positivity)]
  congr 1
  rw [hη]; ring

/-! ## The strengthened invariant

The invariant is the paper's: the iterate carries the *sharp* excursion bound
`a'‖x_n - π(x_n)‖ ≤ 2Kₑ r`, obtained from `‖x_{n+1} - x'_n‖ = η‖g_n‖ ≤
dist(x'_n,S)`, and the look-ahead point carries the one-step bound
`a'‖e_n‖ ≤ Kₑ' r`, which is what places it in the tube at all.  The *sharp*
bound `a'‖e_n‖ ≤ Kₑ s_n` of Lemma 5 is **not** carried: it is re-derived at
every step from `Λ_n ≤ L r²` by `Basin.norm_nres_le_Ke`, exactly as in the
paper.  That is what keeps the domain entry of the radius at `4Kₑ ≤ 42` rather
than at the one-step constant. -/

/-- `a'·√(Λ/μ) = √(Λ/L)`: the coercivity bounds are stated in `√(Λ/μ)`, the
assembly in `s = √(Λ/L)`, and `a' = √(μ/L)` converts between them. -/
theorem ap_mul_sqrt_div_mu {μ η Lc ap Ln : ℝ} (hLc : 0 < Lc) (hmu : 0 < μ)
    (hetaLc : η * Lc = 1) (hapdef : ap = Real.sqrt (μ * η)) (_hLn : 0 ≤ Ln) :
    ap * Real.sqrt (Ln / μ) = Real.sqrt (Ln / Lc) := by
  have hη : η = 1 / Lc := by rw [eq_div_iff hLc.ne']; exact hetaLc
  have hmuη : μ * η = μ / Lc := by rw [hη]; ring
  rw [hapdef, hmuη, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

/-- The four numeric bounds on the coercivity constants over `κ ≥ 1`, packaged.
They are proved in `Basin/Numeric.lean` and supplied once, at the top. -/
structure ConstBounds (a ap th : ℝ) : Prop where
  /-- `Kₑ ≤ 10.4` -/
  ke : Ke a ap ≤ 10.4
  /-- `K_v ≤ 8.807` -/
  kv : Kv a ap th ≤ 8.807
  /-- `K_h ≤ 29.25` -/
  kh : Kh a ap th ≤ 29.25
  /-- `Kₑ' ≤ 39.6` -/
  ke2 : Ke2 a ap th ≤ 39.6

/-- **The domain entry, used.**  From `a'·X ≤ C·r` and `84 r ≤ a'ω` one gets
`84 X ≤ Cω`; every tube bound below is an instance. -/
theorem le_of_dom {ap r ω X C : ℝ} (hap0 : 0 < ap) (hC : 0 ≤ C) (_hr : 0 ≤ r)
    (hdom : 84 * r ≤ ap * ω) (h : ap * X ≤ C * r) : 84 * X ≤ C * ω := by
  have h2 : C * (84 * r) ≤ C * (ap * ω) := mul_le_mul_of_nonneg_left hdom hC
  have h3 : ap * (84 * X) ≤ ap * (C * ω) := by nlinarith
  exact le_of_mul_le_mul_left h3 hap0

/-- The **strengthened** tube invariant. -/
def TubeInvS (G : ReachFrame S τ ω) (f : E d → ℝ) (η ρ : ℝ)
    (s₀ : NesterovState d) (a ap r bd th : ℝ) (n : ℕ) : Prop :=
  look f η ρ s₀ n ∈ halfTube S ω ∧
  ap * ‖G.nres (look f η ρ s₀ n)‖ ≤ Ke2 a ap th * r ∧
  (nesterovSeqGen f η ρ s₀ n).x ∈ halfTube S ω ∧
  ap * ‖G.nres (nesterovSeqGen f η ρ s₀ n).x‖ ≤ 2 * Ke a ap * r ∧
  ‖G.nres (look f η ρ s₀ n)‖ ≤ bd

/-- `x_{n+1} = x'_n - η·∇f(x'_n)`. -/
theorem x_succ_eq (f : E d → ℝ) (η ρ : ℝ) (s₀ : NesterovState d) (n : ℕ) :
    (nesterovSeqGen f η ρ s₀ (n + 1)).x
      = look f η ρ s₀ n - η • gradient f (look f η ρ s₀ n) := rfl

section Step

variable {f : E d → ℝ} {L : ℝ≥0}
  {η ρ Lc SL μ mubar a ap r smu bd th : ℝ} {s₀ : NesterovState d} {n : ℕ}

/-- The iterate is inside the quarter tube: `‖x_n - π(x_n)‖ < ω/4`, which is the
`2·dist < d₀` bookkeeping of the descent bound. -/
theorem nres_x_lt_quarter (G : ReachFrame S τ ω) (ha0' : 0 ≤ a) (ha1 : a < 1)
    (hC : ConstBounds a ap th) (hap0 : 0 < ap) (hr : 0 ≤ r)
    (hdom : 84 * r ≤ ap * ω)
    (h : ap * ‖G.nres (nesterovSeqGen f η ρ s₀ n).x‖ ≤ 2 * Ke a ap * r) :
    ‖G.nres (nesterovSeqGen f η ρ s₀ n).x‖ < ω / 4 := by
  have hω : 0 < ω := G.om_pos
  have hKe0 : (0:ℝ) ≤ 2 * Ke a ap := by
    nlinarith [(Ke_pos ha0' ha1 hap0.le).le]
  have h1 := le_of_dom hap0 hKe0 hr hdom h
  nlinarith [hC.ke, hω]

/-- The look-ahead point is inside the quarter tube.  This uses the **sharp**
bound of Lemma 5, re-derived from `Λ_n ≤ L r²`. -/
theorem nres_look_lt_quarter (G : ReachFrame S τ ω)
    (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL) (hetaLc : η * Lc = 1)
    (hmu : 0 < μ) (hth0 : 0 ≤ th) (hth : th ≤ 1 / 2)
    (hmubar : mubar = (1 - th) * μ) (hadef : a = Real.sqrt (mubar * η))
    (ha1 : a < 1) (hapdef : ap = Real.sqrt (μ * η)) (hsmudef : smu = a * SL)
    (hQG : ∀ y ∈ halfTube S ω, 5 * μ / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f)
    (hC : ConstBounds a ap th) (hap0 : 0 < ap) (hr : 0 ≤ r)
    (hdom : 84 * r ≤ ap * ω)
    (hfv : 0 ≤ f (nesterovSeqGen f η ρ s₀ n).x - fStar f)
    (hxT : (nesterovSeqGen f η ρ s₀ n).x ∈ halfTube S ω)
    (hx'T : look f η ρ s₀ n ∈ halfTube S ω)
    (hLn : basinLyap G f smu (lam a) η ρ s₀ n ≤ Lc * r ^ 2) :
    ap * ‖G.nres (look f η ρ s₀ n)‖ ≤ Ke a ap * r
      ∧ ‖G.nres (look f η ρ s₀ n)‖ < ω / 4 := by
  have hω : 0 < ω := G.om_pos
  have ha0' : (0:ℝ) ≤ a := by rw [hadef]; exact Real.sqrt_nonneg _
  have hlam : 0 < lam a := lam_pos ha0' ha1
  have hLn0 : (0:ℝ) ≤ basinLyap G f smu (lam a) η ρ s₀ n :=
    lyapB_nonneg hlam.le hfv
  have hKe0 : (0:ℝ) ≤ Ke a ap := (Ke_pos ha0' ha1 hap0.le).le
  have hsharp := norm_nres_le_Ke G hLc hSL hSLpos hetaLc hmu hth0 hth hmubar
    hadef ha1 hapdef hsmudef hQG hfv hxT hx'T
  have hconv : ap * Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n / μ)
      = Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n / Lc) :=
    ap_mul_sqrt_div_mu hLc hmu hetaLc hapdef hLn0
  have hs_le : Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n / Lc) ≤ r :=
    sqrt_div_le hLc hr hLn
  have hmain : ap * ‖G.nres (look f η ρ s₀ n)‖ ≤ Ke a ap * r := by
    have h1 : ap * ‖G.nres (look f η ρ s₀ n)‖
        ≤ ap * (Ke a ap * Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n / μ)) :=
      mul_le_mul_of_nonneg_left hsharp hap0.le
    have h2 : ap * (Ke a ap * Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n / μ))
        = Ke a ap * Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n / Lc) := by
      rw [← hconv]; ring
    rw [h2] at h1
    nlinarith [h1, mul_le_mul_of_nonneg_left hs_le hKe0]
  refine ⟨hmain, ?_⟩
  have h1 := le_of_dom hap0 hKe0 hr hdom hmain
  nlinarith [hC.ke, hω]

set_option maxHeartbeats 1000000 in
-- the segment bound instantiates the coercivity chain
/-- **The segment condition.**  `‖x_n - π(x_n)‖ + √η‖v_n‖ ≤ (2Kₑ + K_v)ω/84
< ω/2`, so the whole segment `[x_n, x'_n]` stays in the tube. -/
theorem seg_mem_of_tubeInvS (G : ReachFrame S τ ω)
    (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL) (hetaLc : η * Lc = 1)
    (hmu : 0 < μ) (hth0 : 0 ≤ th) (hth : th ≤ 1 / 2)
    (hmubar : mubar = (1 - th) * μ) (hadef : a = Real.sqrt (mubar * η))
    (ha0 : 0 < a) (ha1 : a < 1)
    (hapdef : ap = Real.sqrt (μ * η)) (hap1 : ap ≤ 1) (hsmudef : smu = a * SL)
    (hbdd : BddBelow (Set.range f))
    (hQG : ∀ y ∈ halfTube S ω, 5 * μ / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f)
    (hC : ConstBounds a ap th) (hap0 : 0 < ap) (hr : 0 ≤ r)
    (hdom : 84 * r ≤ ap * ω)
    (hLn : basinLyap G f smu (lam a) η ρ s₀ n ≤ Lc * r ^ 2)
    (hinv : TubeInvS G f η ρ s₀ a ap r bd th n) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (nesterovSeqGen f η ρ s₀ n).x
        + t • (Real.sqrt η • (nesterovSeqGen f η ρ s₀ n).v) ∈ halfTube S ω := by
  obtain ⟨hx'T, hres', hxT, hresx, hbdn⟩ := hinv
  have hω : 0 < ω := G.om_pos
  have ha0' : (0:ℝ) ≤ a := ha0.le
  have hth1 : th ≤ 1 := by linarith
  have hetapos : 0 < η := by nlinarith
  have hfv : 0 ≤ f (nesterovSeqGen f η ρ s₀ n).x - fStar f :=
    sub_nonneg.mpr (ciInf_le hbdd _)
  have hlam : 0 < lam a := lam_pos ha0' ha1
  have hLn0 : (0:ℝ) ≤ basinLyap G f smu (lam a) η ρ s₀ n :=
    lyapB_nonneg hlam.le hfv
  have hKv0 : (0:ℝ) ≤ Kv a ap th := (Kv_pos ha0' ha1 hap0.le hth1).le
  -- `√η‖v_n‖ ≤ K_v s_n ≤ K_v r`
  have hv := norm_vel_le_Kv G hLc hSL hSLpos hetaLc hmu hth0 hth hmubar hadef ha1
    hapdef hsmudef hQG hfv hxT hx'T
  have hs_le : Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n / Lc) ≤ r :=
    sqrt_div_le hLc hr hLn
  have hstep : Real.sqrt η * ‖(nesterovSeqGen f η ρ s₀ n).v‖
      ≤ Kv a ap th * Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n / Lc) := by
    calc Real.sqrt η * ‖(nesterovSeqGen f η ρ s₀ n).v‖
        ≤ Real.sqrt η * (Kv a ap th
            * Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n)) :=
          mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg η)
      _ = Kv a ap th * (Real.sqrt η
            * Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n)) := by ring
      _ = Kv a ap th
            * Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n / Lc) := by
          rw [sqrt_eta_mul_sqrt hLc hetaLc hLn0]
  have hvr : 84 * (Real.sqrt η * ‖(nesterovSeqGen f η ρ s₀ n).v‖)
      ≤ Kv a ap th * ω := by
    have h1 : Real.sqrt η * ‖(nesterovSeqGen f η ρ s₀ n).v‖ ≤ Kv a ap th * r := by
      nlinarith [hstep, mul_le_mul_of_nonneg_left hs_le hKv0]
    have h2 : 84 * r ≤ ω := by nlinarith [hdom, hap0, hω.le]
    nlinarith [h1, h2]
  -- `‖x_n - π(x_n)‖ ≤ 2Kₑ ω/84`
  have hKe0 : (0:ℝ) ≤ 2 * Ke a ap := by
    nlinarith [(Ke_pos ha0' ha1 hap0.le).le]
  have hxr := le_of_dom hap0 hKe0 hr hdom hresx
  -- the segment
  intro t ht0 ht1
  refine halfTube_step G hxT ?_
  have hsub : (nesterovSeqGen f η ρ s₀ n).x
      + t • (Real.sqrt η • (nesterovSeqGen f η ρ s₀ n).v)
      - (nesterovSeqGen f η ρ s₀ n).x
      = t • (Real.sqrt η • (nesterovSeqGen f η ρ s₀ n).v) := by abel
  rw [hsub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht0, abs_of_nonneg (Real.sqrt_nonneg η)]
  have hvn : (0:ℝ) ≤ Real.sqrt η * ‖(nesterovSeqGen f η ρ s₀ n).v‖ := by positivity
  have hmono : t * (Real.sqrt η * ‖(nesterovSeqGen f η ρ s₀ n).v‖)
      ≤ 1 * (Real.sqrt η * ‖(nesterovSeqGen f η ρ s₀ n).v‖) :=
    mul_le_mul_of_nonneg_right ht1 hvn
  nlinarith [hxr, hvr, hC.ke, hC.kv, hω]

/-! ## Propagation -/

set_option maxHeartbeats 1000000 in
-- the step instantiates the coercivity chain three times
/-- **The strengthened invariant propagates.** -/
theorem tubeInvS_step (G : ReachFrame S τ ω)
    (hLcL : Lc = (L : ℝ)) (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL)
    (hetaLc : η * Lc = 1) (hmu : 0 < μ) (hth0 : 0 ≤ th) (hth : th ≤ 1 / 2)
    (hmubar : mubar = (1 - th) * μ) (hadef : a = Real.sqrt (mubar * η))
    (ha0 : 0 < a) (ha1 : a < 1)
    (hapdef : ap = Real.sqrt (μ * η)) (hap1 : ap ≤ 1) (hsmudef : smu = a * SL)
    (hrho : ρ = (1 - a) / (1 + a))
    (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    (hbdd : BddBelow (Set.range f))
    (hQG : ∀ y ∈ halfTube S ω, 5 * μ / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f)
    (hC : ConstBounds a ap th) (hap0 : 0 < ap) (hr : 0 ≤ r)
    (hdom : 84 * r ≤ ap * ω)
    (hbdK : Ke2 a ap th * r ≤ ap * bd)
    (hLn : basinLyap G f smu (lam a) η ρ s₀ n ≤ Lc * r ^ 2)
    (hinv : TubeInvS G f η ρ s₀ a ap r bd th n) :
    TubeInvS G f η ρ s₀ a ap r bd th (n + 1) := by
  obtain ⟨hx'T, hres', hxT, hresx, hbdn⟩ := hinv
  have hω : 0 < ω := G.om_pos
  have ha0' : (0:ℝ) ≤ a := ha0.le
  have hth1 : th ≤ 1 := by linarith
  have hetapos : 0 < η := by nlinarith
  have hLpos : 0 < (L : ℝ) := hLcL ▸ hLc
  have hfv : 0 ≤ f (nesterovSeqGen f η ρ s₀ n).x - fStar f :=
    sub_nonneg.mpr (ciInf_le hbdd _)
  have hlam : 0 < lam a := lam_pos ha0' ha1
  have hLn0 : (0:ℝ) ≤ basinLyap G f smu (lam a) η ρ s₀ n :=
    lyapB_nonneg hlam.le hfv
  have hKe0 : (0:ℝ) ≤ Ke a ap := (Ke_pos ha0' ha1 hap0.le).le
  have hKh0 : (0:ℝ) ≤ Kh a ap th := (Kh_pos ha0' ha1 hap0.le hth1).le
  have hKe20 : (0:ℝ) ≤ Ke2 a ap th := (Ke2_pos ha0' ha1 hap0.le hth1).le
  have hs_le : Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n / Lc) ≤ r :=
    sqrt_div_le hLc hr hLn
  have hs_nn : (0:ℝ) ≤ Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n / Lc) :=
    Real.sqrt_nonneg _
  -- the quarter-tube bounds
  have hsmallx : ‖G.nres (nesterovSeqGen f η ρ s₀ n).x‖ < ω / 4 :=
    nres_x_lt_quarter G ha0' ha1 hC hap0 hr hdom hresx
  obtain ⟨hsharp, hsmallx'⟩ := nres_look_lt_quarter G hLc hSL hSLpos hetaLc hmu
    hth0 hth hmubar hadef ha1 hapdef hsmudef hQG hC hap0 hr hdom hfv hxT hx'T hLn
  -- the segment condition
  have hseg := seg_mem_of_tubeInvS G hLc hSL hSLpos hetaLc hmu hth0 hth hmubar
    hadef ha0 ha1 hapdef hap1 hsmudef hbdd hQG hC hap0 hr hdom hLn
    ⟨hx'T, hres', hxT, hresx, hbdn⟩
  -- **(1)** the displacement, and hence `x'_{n+1} ∈ halfTube`
  have hdisp := coerc_disp G hLcL hLc hSL hSLpos hetaLc hmu hth0 hth hmubar hadef
    ha1 hapdef hsmudef hrho hS hf_diff hf_lip hbdd hQG hfv hxT hx'T hsmallx
    hsmallx' hseg
  simp only [sPar] at hdisp
  have hstepr : ‖look f η ρ s₀ (n + 1) - look f η ρ s₀ n‖ ≤ Kh a ap th * r := by
    nlinarith [hdisp, mul_le_mul_of_nonneg_left hs_le hKh0]
  have hlook1 : look f η ρ s₀ (n + 1) ∈ halfTube S ω := by
    refine halfTube_step G hx'T ?_
    have h84r : 84 * r ≤ ω := by nlinarith [hdom, hap0, hω.le]
    have hlk := le_of_dom hap0 hKe0 hr hdom hsharp
    nlinarith [hstepr, hlk, hC.ke, hC.kh, hω]
  -- **(2)** the one-step bound on the normal residual at `x'_{n+1}`
  have hnrm := coerc_nrm_ap G hLcL hLc hSL hSLpos hetaLc hmu hth0 hth hmubar hadef
    ha1 hapdef hsmudef hrho hS hf_diff hf_lip hbdd hQG hfv hxT hx'T hlook1
    hsmallx hsmallx' hseg
  simp only [sPar] at hnrm
  have hres1 : ap * ‖G.nres (look f η ρ s₀ (n + 1))‖ ≤ Ke2 a ap th * r := by
    have h : (Ke a ap + Kh a ap th * ap) = Ke2 a ap th := rfl
    rw [h] at hnrm
    nlinarith [hnrm, mul_le_mul_of_nonneg_left hs_le hKe20]
  have hbd1 : ‖G.nres (look f η ρ s₀ (n + 1))‖ ≤ bd := by
    have h : ap * ‖G.nres (look f η ρ s₀ (n + 1))‖ ≤ ap * bd := by linarith
    exact le_of_mul_le_mul_left h hap0
  -- **(3)** the iterate `x_{n+1} = x'_n - η∇f(x'_n)`: `‖e‖` at most doubles
  have hgrad : ‖gradient f (look f η ρ s₀ n)‖
      ≤ (L : ℝ) * ‖G.nres (look f η ρ s₀ n)‖ :=
    norm_grad_le_L_nres G f L hS hf_lip _ hx'T
  have hxstep : ‖(nesterovSeqGen f η ρ s₀ (n + 1)).x - look f η ρ s₀ n‖
      ≤ ‖G.nres (look f η ρ s₀ n)‖ := by
    have hE : (nesterovSeqGen f η ρ s₀ (n + 1)).x - look f η ρ s₀ n
        = -(η • gradient f (look f η ρ s₀ n)) := by rw [x_succ_eq]; abel
    rw [hE, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hetapos.le]
    calc η * ‖gradient f (look f η ρ s₀ n)‖
        ≤ η * ((L : ℝ) * ‖G.nres (look f η ρ s₀ n)‖) :=
          mul_le_mul_of_nonneg_left hgrad hetapos.le
      _ = (η * Lc) * ‖G.nres (look f η ρ s₀ n)‖ := by rw [hLcL]; ring
      _ = ‖G.nres (look f η ρ s₀ n)‖ := by rw [hetaLc]; ring
  have hxmem1 : (nesterovSeqGen f η ρ s₀ (n + 1)).x ∈ halfTube S ω := by
    refine halfTube_step G hx'T ?_
    linarith [hxstep, hsmallx', hω]
  have hxres1 : ap * ‖G.nres (nesterovSeqGen f η ρ s₀ (n + 1)).x‖
      ≤ 2 * Ke a ap * r := by
    have h := G.norm_nres_le_add (look f η ρ s₀ n)
      (nesterovSeqGen f η ρ s₀ (n + 1)).x hx'T hxmem1
    have h2 : ‖G.nres (nesterovSeqGen f η ρ s₀ (n + 1)).x‖
        ≤ 2 * ‖G.nres (look f η ρ s₀ n)‖ := by linarith [h, hxstep]
    nlinarith [mul_le_mul_of_nonneg_left h2 hap0.le, hsharp]
  exact ⟨hlook1, hres1, hxmem1, hxres1, hbd1⟩

/-! ## The base case -/

set_option maxHeartbeats 1000000 in
-- the base case instantiates Lemma 5 at `n = 0`
/-- **The base case.**  With `v₀ = 0` one has `x'₀ = x₀`, and Lemma 5 at `n = 0`
gives `a'‖e₀‖ ≤ Kₑ r`, which is below both carried bounds. -/
theorem tubeInvS_zero (G : ReachFrame S τ ω) (x₀ : E d)
    (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL) (hetaLc : η * Lc = 1)
    (hmu : 0 < μ) (hth0 : 0 ≤ th) (hth : th ≤ 1 / 2)
    (hmubar : mubar = (1 - th) * μ) (hadef : a = Real.sqrt (mubar * η))
    (ha1 : a < 1) (hapdef : ap = Real.sqrt (μ * η)) (hsmudef : smu = a * SL)
    (hbdd : BddBelow (Set.range f))
    (hQG : ∀ y ∈ halfTube S ω, 5 * μ / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f)
    (hap0 : 0 < ap) (hr : 0 ≤ r)
    (hbdK : Ke2 a ap th * r ≤ ap * bd)
    (hx₀ : x₀ ∈ halfTube S ω)
    (hL0 : basinLyap G f smu (lam a) η ρ (⟨x₀, 0⟩ : NesterovState d) 0
      ≤ Lc * r ^ 2) :
    TubeInvS G f η ρ (⟨x₀, 0⟩ : NesterovState d) a ap r bd th 0 := by
  have ha0' : (0:ℝ) ≤ a := by rw [hadef]; exact Real.sqrt_nonneg _
  have hth1 : th ≤ 1 := by linarith
  have hlk : look f η ρ (⟨x₀, 0⟩ : NesterovState d) 0 = x₀ := by
    simp [look, nesterovSeqGen, NesterovState.lookahead]
  have hxk : (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) 0).x = x₀ := rfl
  have hfv : 0 ≤ f (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) 0).x
      - fStar f := sub_nonneg.mpr (ciInf_le hbdd _)
  have hxT : (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) 0).x
      ∈ halfTube S ω := by rw [hxk]; exact hx₀
  have hx'T : look f η ρ (⟨x₀, 0⟩ : NesterovState d) 0 ∈ halfTube S ω := by
    rw [hlk]; exact hx₀
  have hlam : 0 < lam a := lam_pos ha0' ha1
  have hLn0 : (0:ℝ) ≤ basinLyap G f smu (lam a) η ρ (⟨x₀, 0⟩ : NesterovState d) 0 :=
    lyapB_nonneg hlam.le hfv
  have hKe0 : (0:ℝ) ≤ Ke a ap := (Ke_pos ha0' ha1 hap0.le).le
  have hKh0 : (0:ℝ) < Kh a ap th := Kh_pos ha0' ha1 hap0.le hth1
  have hsharp := norm_nres_le_Ke G hLc hSL hSLpos hetaLc hmu hth0 hth hmubar
    hadef ha1 hapdef hsmudef hQG hfv hxT hx'T
  have hconv : ap * Real.sqrt (basinLyap G f smu (lam a) η ρ
        (⟨x₀, 0⟩ : NesterovState d) 0 / μ)
      = Real.sqrt (basinLyap G f smu (lam a) η ρ
        (⟨x₀, 0⟩ : NesterovState d) 0 / Lc) :=
    ap_mul_sqrt_div_mu hLc hmu hetaLc hapdef hLn0
  have hs_le : Real.sqrt (basinLyap G f smu (lam a) η ρ
      (⟨x₀, 0⟩ : NesterovState d) 0 / Lc) ≤ r := sqrt_div_le hLc hr hL0
  have hmain : ap * ‖G.nres (look f η ρ (⟨x₀, 0⟩ : NesterovState d) 0)‖
      ≤ Ke a ap * r := by
    have h1 : ap * ‖G.nres (look f η ρ (⟨x₀, 0⟩ : NesterovState d) 0)‖
        ≤ ap * (Ke a ap * Real.sqrt (basinLyap G f smu (lam a) η ρ
            (⟨x₀, 0⟩ : NesterovState d) 0 / μ)) :=
      mul_le_mul_of_nonneg_left hsharp hap0.le
    have h2 : ap * (Ke a ap * Real.sqrt (basinLyap G f smu (lam a) η ρ
          (⟨x₀, 0⟩ : NesterovState d) 0 / μ))
        = Ke a ap * Real.sqrt (basinLyap G f smu (lam a) η ρ
          (⟨x₀, 0⟩ : NesterovState d) 0 / Lc) := by
      rw [← hconv]; ring
    rw [h2] at h1
    nlinarith [h1, mul_le_mul_of_nonneg_left hs_le hKe0]
  have hKeKe2 : Ke a ap * r ≤ Ke2 a ap th * r := by
    have : Ke a ap ≤ Ke2 a ap th := by
      simp only [Ke2]; nlinarith [mul_nonneg hKh0.le hap0.le]
    nlinarith
  have hbd0 : ‖G.nres (look f η ρ (⟨x₀, 0⟩ : NesterovState d) 0)‖ ≤ bd := by
    have h : ap * ‖G.nres (look f η ρ (⟨x₀, 0⟩ : NesterovState d) 0)‖ ≤ ap * bd := by
      linarith
    exact le_of_mul_le_mul_left h hap0
  refine ⟨hx'T, by linarith, hxT, ?_, hbd0⟩
  have hxe : G.nres (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) 0).x
      = G.nres (look f η ρ (⟨x₀, 0⟩ : NesterovState d) 0) := by rw [hxk, hlk]
  rw [hxe]
  nlinarith [hmain, hKe0, hr]

end Step

end Basin

end
