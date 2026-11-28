import Basin.TubeStrong
import Basin.FrozenStep

/-!
# the accelerated basin theorem

The trajectory-level statement.  Its hypotheses are of four kinds:

* **parameter identities** of the paper's tuning
  (`η = 1/L`, `ρ = (1-a)/(1+a)`, `a = √(μ̄η)`, `μ̄ = (1-θ)μ`, `a' = √(μ/L)`),
* the **analytic data** of (A2)–(A4) on the working tube
  (`S = argminSet f`, differentiability and `L`-Lipschitz gradient, boundedness
  below, quadratic growth, aiming, the one-sided Hessian bound), together with
  the geometric data (A1) packaged in the `ReachFrame` and its frame-rotation
  bound `hvar` = (R2),
* the **numeric side conditions** `hC`, `hel`, `hel2`, `hsmall`, the budget
  `r·C_E ≤ θaτ` with the initialization `Λ₀ ≤ L r²`, and the domain entry
  `hdom : 84 r ≤ a'ω`, all of which `Basin/FromReach.lean` discharges from
  (A1)–(A4) and the radius (3),
* the **entry condition** `x₀ ∈ halfTube S ω`.

Nothing about the trajectory is assumed.  In particular `htube`, `hfrozen`
(Proposition 2) and `hvel`/`hdisp`/`hnrm` (Lemma 5) are all discharged here:

* `hfrozen` by `frozen_step_basin`,
* `hvel`, `hdisp`, `hnrm` by `coerc_vel`, `coerc_disp`, `coerc_nrm_ap`,
* `htube` by `tubeInvS_step`, and it appears in the **conclusion**.

The induction carries the strengthened invariant `TubeInvS` of
`Basin/TubeStrong.lean`, which is what the coercivity lemmas consume; the
scalar assembly is `basin_decay_with_invariant_budget`, `Assembly.lean`'s
induction with the (already available) bound `Λ_n ≤ L r²` threaded through to
the guarded hypotheses, because the coercivity bounds need it to place the
descent segment inside the tube.
-/

noncomputable section

open scoped NNReal

namespace Basin

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

/-! ## The scalar assembly, with the budget bound threaded through -/

/-- **The scalar induction.**  An abstract predicate `Inv` is propagated
alongside the decay, so that tube membership becomes part of the *conclusion*
rather than a hypothesis, and the bound `Λ_n ≤ L r²` — which the induction has
anyway — is made available to the guarded hypotheses.  The coercivity bounds
need it: it is what puts the descent segment `[x_n, x'_n]` inside the tube. -/
theorem basin_decay_with_invariant_budget
    {Lyap Err : ℕ → ℝ} {Inv : ℕ → Prop} {Lc r tau CE CEl Q th a : ℝ}
    (hLc : 0 < Lc) (hr : 0 ≤ r) (htau : 0 < tau)
    (hCE : CE = CEl + Q / 14500) (hCEpos : 0 < CE)
    (hQ : 0 ≤ Q) (hrad : 14500 * r ≤ tau)
    (_hth : 0 ≤ th) (hth2 : th ≤ 1 / 2) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hbudget : r * CE ≤ th * a * tau)
    (hL0 : Lyap 0 ≤ Lc * r ^ 2)
    (hLnn : ∀ n, 0 ≤ Lyap n)
    (hInv0 : Inv 0)
    (hInvStep : ∀ n, Inv n → Lyap n ≤ Lc * r ^ 2 → Inv (n + 1))
    (hstep : ∀ n, Inv n → Inv (n + 1) → Lyap n ≤ Lc * r ^ 2 →
      Lyap (n + 1) ≤ (1 - a) * Lyap n + Err n)
    (herr : ∀ n, Inv n → Inv (n + 1) → Lyap n ≤ Lc * r ^ 2 → Err n * tau ^ 2
      ≤ Lc * (Real.sqrt (Lyap n / Lc)) ^ 3 * tau * CEl
        + Lc * (Real.sqrt (Lyap n / Lc)) ^ 4 * Q) :
    ∀ n, Inv n ∧ Lyap n ≤ (1 - (1 - th) * a) ^ n * Lyap 0 := by
  set q : ℝ := 1 - (1 - th) * a with hq_def
  have hq0 : 0 ≤ q := by
    have h1 : (1 - th) * a ≤ 1 := by nlinarith
    simp only [hq_def]; linarith
  have hq1 : q ≤ 1 := by
    have : 0 ≤ (1 - th) * a := by nlinarith
    simp only [hq_def]; linarith
  have one_step : ∀ n, Inv n → Inv (n + 1) → Lyap n ≤ Lc * r ^ 2 →
      Lyap (n + 1) ≤ q * Lyap n := by
    intro n hin hin1 hn
    have hs : Real.sqrt (Lyap n / Lc) ≤ r := sqrt_div_le hLc hr hn
    have hsnn : 0 ≤ Real.sqrt (Lyap n / Lc) := Real.sqrt_nonneg _
    have hbud' : Real.sqrt (Lyap n / Lc) * CE ≤ th * a * tau :=
      le_trans (mul_le_mul_of_nonneg_right hs hCEpos.le) hbudget
    have h15 : 14500 * Real.sqrt (Lyap n / Lc) ≤ tau := by
      have := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 14500)
      linarith
    have habs := budget_absorb (E := Err n) (Lc := Lc)
      (s := Real.sqrt (Lyap n / Lc)) (tau := tau) (CEv := CE) (CEl := CEl)
      (Q := Q) (th := th) (a := a)
      hsnn htau hLc.le hCE hQ h15 hbud'
      (herr n hin hin1 hn)
    have hEq : Lc * (Real.sqrt (Lyap n / Lc)) ^ 2 = Lyap n :=
      Lc_mul_sq_sqrt hLc (hLnn n)
    have habs' : Err n ≤ th * a * Lyap n := by
      calc Err n ≤ th * a * Lc * (Real.sqrt (Lyap n / Lc)) ^ 2 := habs
        _ = th * a * (Lc * (Real.sqrt (Lyap n / Lc)) ^ 2) := by ring
        _ = th * a * Lyap n := by rw [hEq]
    have hst := hstep n hin hin1 hn
    simp only [hq_def]
    nlinarith [habs', hst]
  have main : ∀ n, Inv n ∧ Lyap n ≤ q ^ n * Lyap 0 := by
    intro n
    induction n with
    | zero => exact ⟨hInv0, by simp⟩
    | succ k ih =>
        obtain ⟨hik, hlk⟩ := ih
        have hk0 : Lyap k ≤ Lyap 0 := by
          have hqk : q ^ k ≤ 1 := pow_le_one₀ hq0 hq1
          calc Lyap k ≤ q ^ k * Lyap 0 := hlk
            _ ≤ 1 * Lyap 0 := mul_le_mul_of_nonneg_right hqk (hLnn 0)
            _ = Lyap 0 := one_mul _
        have hkr : Lyap k ≤ Lc * r ^ 2 := le_trans hk0 hL0
        have hik1 : Inv (k + 1) := hInvStep k hik hkr
        refine ⟨hik1, ?_⟩
        calc Lyap (k + 1) ≤ q * Lyap k := one_step k hik hik1 hkr
          _ ≤ q * (q ^ k * Lyap 0) := mul_le_mul_of_nonneg_left hlk hq0
          _ = q ^ (k + 1) * Lyap 0 := by ring
  exact main

/-! ## The theorem -/

set_option maxHeartbeats 4000000 in
-- the assembly instantiates the whole coercivity chain at once; raise the budget
/-- **this development, the accelerated basin theorem.**

Under the paper's tuning, (A1)–(A4), the budget `r·C_E ≤ θaτ₀` of (8) and the
entry condition, the Nesterov trajectory started at `x₀` with zero
velocity never leaves the working tube, and its moving-frame Lyapunov
function contracts by `1 - (1-θ)a` at every step. -/
theorem accelerated_basin (G : ReachFrame S τ ω)
    {f : E d → ℝ} {L : ℝ≥0} {η ρ Lc SL μ mubar a ap th r ε el : ℝ} {x₀ : E d}
    -- parameters (the paper's tuning), all tied
    (hLcL : Lc = (L : ℝ)) (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL)
    (hetaLc : η * Lc = 1) (hmu : 0 < μ) (_hmuLc : μ ≤ Lc)
    (hth0 : 0 < th) (hth : th ≤ 1 / 2)
    (hmubar : mubar = (1 - th) * μ) (hadef : a = Real.sqrt (mubar * η))
    (ha0 : 0 < a) (ha1 : a < 1)
    (hapdef : ap = Real.sqrt (μ * η)) (hrho : ρ = (1 - a) / (1 + a))
    -- (A1)–(A4)
    (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    (hbdd : BddBelow (Set.range f))
    (hQG : ∀ y ∈ halfTube S ω, 5 * μ / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f)
    (haim : ∀ y ∈ halfTube S ω,
      @inner ℝ _ _ (gradient f y) (G.nres y)
        ≥ f y - fStar f + mubar / 2 * ‖G.nres y‖ ^ 2)
    (hhess : ∀ y ∈ halfTube S ω, ∀ z ∈ halfTube S ω,
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → z + t • (y - z) ∈ halfTube S ω) →
      @inner ℝ _ _ (gradient f y) (y - z) ≥ f y - f z - ε / 2 * ‖y - z‖ ^ 2)
    (hε_pos : 0 < ε) (hε : ε * η ≤ a)
    -- the budget of (8) and the entry condition
    -- the (R3) constant available on the tube the iterates occupy
    (hel : 1 ≤ el) (hel2 : el ≤ 2)
    -- **(R2)** the tangent-space variation bound, supplied from outside
    (hvar : ∀ p ∈ S, ∀ q ∈ S, ‖p - q‖ < ω → ‖G.tang p - G.tang q‖ ≤ ‖p - q‖ / τ)
    (hr : 0 ≤ r) (hbudget : r * CE el a ap th ≤ th * a * τ)
    (hdom : 84 * r ≤ ap * ω)
    (hC : ConstBounds a ap th) (hap0' : 0 < ap) (hap1 : ap ≤ 1)
    (hrad : 14500 * r ≤ τ)
    (hsmall : el * (Ke2 a ap th * r) ≤ (el - 1) * (a * τ))
    (hx₀ : x₀ ∈ halfTube S ω)
    (hL0 : basinLyap G f (a * SL) (lam a) η ρ (⟨x₀, 0⟩ : NesterovState d) 0
      ≤ Lc * r ^ 2) :
    ∀ n : ℕ,
      look f η ρ (⟨x₀, 0⟩ : NesterovState d) n ∈ halfTube S ω ∧
      (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x ∈ halfTube S ω ∧
      basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n
        ≤ (1 - (1 - th) * a) ^ n
          * basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ 0 := by
  ---- parameter algebra -------------------------------------------------------
  have hτ : 0 < τ := G.tau_pos
  have hω : 0 < ω := G.om_pos
  have hωτ : ω ≤ τ := G.om_le
  have hLpos : 0 < (L : ℝ) := hLcL ▸ hLc
  have hetapos : 0 < η := by nlinarith
  have heta : η = 1 / Lc := by rw [eq_div_iff hLc.ne']; exact hetaLc
  have hetaL : η = 1 / (L : ℝ) := by rw [heta, hLcL]
  have hsqeta : Real.sqrt η = 1 / SL := by
    have hq : η = (1 / SL) ^ 2 := by rw [heta, ← hSL]; field_simp
    rw [hq, Real.sqrt_sq (by positivity)]
  have ha0' : (0:ℝ) ≤ a := ha0.le
  have hap0 : (0:ℝ) ≤ ap := by rw [hapdef]; exact Real.sqrt_nonneg _
  have hth0' : (0:ℝ) ≤ th := hth0.le
  have hth1 : th ≤ 1 := by linarith
  have hmubar0 : 0 < mubar := by rw [hmubar]; nlinarith
  have hsmu_eq : a * SL = Real.sqrt mubar := by
    rw [hadef, Real.sqrt_mul hmubar0.le, hsqeta]
    field_simp
  have haap : a = Real.sqrt (1 - th) * ap := by
    rw [hadef, hapdef, hmubar, show (1 - th) * μ * η = (1 - th) * (μ * η) by ring,
      Real.sqrt_mul (by linarith : (0:ℝ) ≤ 1 - th)]
  have hsth1 : Real.sqrt (1 - th) ≤ 1 := by
    have h := Real.sqrt_le_sqrt (by linarith : (1:ℝ) - th ≤ 1)
    simpa using h
  have hap : a ≤ ap := by
    rw [haap]
    calc Real.sqrt (1 - th) * ap ≤ 1 * ap :=
          mul_le_mul_of_nonneg_right hsth1 hap0
      _ = ap := one_mul _
  have hasth : a ≤ Real.sqrt (1 - th) * ap := le_of_eq haap
  have hsth0 : (0:ℝ) ≤ Real.sqrt (1 - th) := Real.sqrt_nonneg _
  have hlam : 0 < lam a := lam_pos ha0' ha1
  ---- the small tube the iterates occupy, and the sharp (R3) constant ---------
  have helpos : (0:ℝ) < el := by linarith
  set bd : ℝ := min (τ - τ / el) (ω / 2) with hbddef
  have hτel : τ / el ≤ τ := by rw [div_le_iff₀ helpos]; nlinarith
  have hbdnn : (0:ℝ) ≤ bd := le_min (by linarith) (by linarith)
  have hbdhalf : bd ≤ ω / 2 := min_le_right _ _
  have hbdel : bd ≤ τ - τ / el := min_le_left _ _
  -- the (R3) constant available at radius `bd` is at most `el`
  have hbdlt : bd < τ := by
    have : (0:ℝ) < τ / el := by positivity
    have h := hbdel; linarith
  have hquot : τ / (τ - bd) ≤ el := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < τ - bd)]
    have h : τ / el ≤ τ - bd := by linarith
    have := mul_le_mul_of_nonneg_left h helpos.le
    rw [mul_div_cancel₀ _ (ne_of_gt helpos)] at this
    linarith
  have hKe2nn : (0:ℝ) ≤ Ke2 a ap th := (Ke2_pos ha0' ha1 hap0 hth1).le
  have hbdKap : Ke2 a ap th * r ≤ ap * bd := by
    have h1 : Ke2 a ap th * r ≤ ap * (τ - τ / el) := by
      have hA : Ke2 a ap th * r ≤ a * (τ - τ / el) := by
        have habd : a * (τ - τ / el) = a * τ * (el - 1) / el := by field_simp
        rw [habd, le_div_iff₀ helpos]
        nlinarith [hsmall]
      have hnn : (0:ℝ) ≤ τ - τ / el := by
        have : τ / el ≤ τ := by rw [div_le_iff₀ helpos]; nlinarith
        linarith
      nlinarith [hA, mul_le_mul_of_nonneg_right hap hnn]
    have h2 : Ke2 a ap th * r ≤ ap * (ω / 2) := by
      have h : Ke2 a ap th * (84 * r) ≤ Ke2 a ap th * (ap * ω) :=
        mul_le_mul_of_nonneg_left hdom hKe2nn
      nlinarith [h, hC.ke2, mul_nonneg hap0 hω.le]
    simp only [hbddef]
    rcases le_total (τ - τ / el) (ω / 2) with h | h
    · rw [min_eq_left h]; exact h1
    · rw [min_eq_right h]; exact h2
  have hthτ : th * ω / 6 ≤ ω / 12 := by
    nlinarith [mul_le_mul_of_nonneg_right hth hω.le]
  have hKe : (0:ℝ) ≤ Ke a ap := (Ke_pos ha0' ha1 hap0).le
  have hKh : (0:ℝ) ≤ Kh a ap th := (Kh_pos ha0' ha1 hap0 hth1).le
  have hKw : (0:ℝ) ≤ Kw a ap th := (Kw_pos ha0' ha1 hap0 hth1).le
  ---- nonnegativity along the trajectory --------------------------------------
  have hfv : ∀ n, 0 ≤ f (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x
      - fStar f := fun n => sub_nonneg.mpr (ciInf_le hbdd _)
  have hLnn : ∀ n, 0 ≤ basinLyap G f (a * SL) (lam a) η ρ
      (⟨x₀, 0⟩ : NesterovState d) n := fun n => lyapB_nonneg hlam.le (hfv n)
  have hQnn : (0:ℝ) ≤ CEquad el a ap th := CEquad_nonneg ha0' ha1
  ---- the strengthened tube invariant -----------------------------------------
  have hInv0 : TubeInvS G f η ρ (⟨x₀, 0⟩ : NesterovState d)
      a ap r bd th 0 :=
    tubeInvS_zero G x₀ hLc hSL hSLpos hetaLc hmu hth0' hth hmubar hadef ha1
      hapdef rfl hbdd hQG hap0' hr hbdKap hx₀ hL0
  have hInvStep : ∀ n,
      TubeInvS G f η ρ (⟨x₀, 0⟩ : NesterovState d) a ap r bd th n →
      basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n ≤ Lc * r ^ 2 →
      TubeInvS G f η ρ ⟨x₀, 0⟩ a ap r bd th (n + 1) := by
    intro n hin hn
    exact tubeInvS_step G hLcL hLc hSL hSLpos hetaLc hmu hth0' hth hmubar hadef
      ha0 ha1 hapdef hap1 rfl hrho hS hf_diff hf_lip hbdd hQG hC hap0' hr hdom
      hbdKap hn hin
  ---- **(R3)** on the small tube, for one step of the trajectory --------------
  have hlipn : ∀ n,
      TubeInvS G f η ρ (⟨x₀, 0⟩ : NesterovState d) a ap r bd th n →
      TubeInvS G f η ρ (⟨x₀, 0⟩ : NesterovState d) a ap r bd th (n + 1) →
      ‖G.proj (look f η ρ (⟨x₀, 0⟩ : NesterovState d) (n + 1))
          - G.proj (look f η ρ (⟨x₀, 0⟩ : NesterovState d) n)‖
        ≤ el * ‖look f η ρ (⟨x₀, 0⟩ : NesterovState d) (n + 1)
            - look f η ρ (⟨x₀, 0⟩ : NesterovState d) n‖ := by
    intro n hin hin1
    have h1 : Metric.infDist (look f η ρ (⟨x₀, 0⟩ : NesterovState d) n) S ≤ bd := by
      rw [← G.norm_nres_eq _ hin.1]; exact hin.2.2.2.2
    have h2 : Metric.infDist
        (look f η ρ (⟨x₀, 0⟩ : NesterovState d) (n + 1)) S ≤ bd := by
      rw [← G.norm_nres_eq _ hin1.1]; exact hin1.2.2.2.2
    have h := G.proj_lip_on bd hbdnn hbdhalf _ h2 _ h1
    refine le_trans h (mul_le_mul_of_nonneg_right hquot (norm_nonneg _))
  ---- the quarter-tube bounds and the segment condition ------------------------
  have hsmallx : ∀ n,
      TubeInvS G f η ρ (⟨x₀, 0⟩ : NesterovState d) a ap r bd th n →
      ‖G.nres (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x‖ < ω / 4 :=
    fun n hin => nres_x_lt_quarter G ha0' ha1 hC hap0' hr hdom hin.2.2.2.1
  have hsmallx' : ∀ n,
      TubeInvS G f η ρ (⟨x₀, 0⟩ : NesterovState d) a ap r bd th n →
      basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n ≤ Lc * r ^ 2 →
      ‖G.nres (look f η ρ (⟨x₀, 0⟩ : NesterovState d) n)‖ < ω / 4 :=
    fun n hin hn => (nres_look_lt_quarter G hLc hSL hSLpos hetaLc hmu hth0' hth
      hmubar hadef ha1 hapdef rfl hQG hC hap0' hr hdom (hfv n) hin.2.2.1 hin.1 hn).2
  have hsegF : ∀ n,
      TubeInvS G f η ρ (⟨x₀, 0⟩ : NesterovState d) a ap r bd th n →
      basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n ≤ Lc * r ^ 2 →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x
          + t • (Real.sqrt η
              • (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).v)
          ∈ halfTube S ω := by
    intro n hin hn
    exact seg_mem_of_tubeInvS G hLc hSL hSLpos hetaLc hmu hth0' hth hmubar hadef
      ha0 ha1 hapdef hap1 rfl hbdd hQG hC hap0' hr hdom hn hin
  ---- Proposition 2: the frozen step ------------------------------------------------
  have hfrozen : ∀ n,
      TubeInvS G f η ρ (⟨x₀, 0⟩ : NesterovState d) a ap r bd th n →
      basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n ≤ Lc * r ^ 2 →
      lyapB (G.tang (G.proj (look f η ρ (⟨x₀, 0⟩ : NesterovState d) n)))
          (a * SL) (lam a)
          (f (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) (n + 1)).x - fStar f)
          (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) (n + 1)).v
          (G.frozenNres (look f η ρ (⟨x₀, 0⟩ : NesterovState d) n)
            (look f η ρ (⟨x₀, 0⟩ : NesterovState d) (n + 1)))
        ≤ (1 - a) * basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n := by
    intro n hin hn
    -- the descent chord `[x_n, x'_n]` lies in the tube: this is `hsegF`
    have hchord := hsegF n hin hn
    have hsm' : ‖G.nres (look f η ρ (⟨x₀, 0⟩ : NesterovState d) n)‖ < ω / 4 :=
      hsmallx' n hin hn
    obtain ⟨hx'T, hres', hxT, hresx, hbdn⟩ := hin
    -- the descent step, from `L`-smoothness along the gradient segment
    have hdesc0 := lsmooth_descent_at f L hLpos (halfTube_isOpen S ω) hf_diff
      hf_lip (look f η ρ (⟨x₀, 0⟩ : NesterovState d) n) hx'T
      (segment_mem_halfTube G f L hLpos hS hf_lip
        (look f η ρ (⟨x₀, 0⟩ : NesterovState d) n) hx'T hsm') η hetaL
    have h_descent :
        f (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) (n + 1)).x
          ≤ f (look f η ρ (⟨x₀, 0⟩ : NesterovState d) n)
            - η / 2 * ‖gradient f (look f η ρ (⟨x₀, 0⟩ : NesterovState d) n)‖ ^ 2 := by
      rw [x_succ_eq]; exact hdesc0
    have h_aim := haim _ hx'T
    -- `x'_n - x_n = √η·v_n`, so the guard of `hhess` is exactly `hchord`
    have hlk : look f η ρ (⟨x₀, 0⟩ : NesterovState d) n
        - (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).x
        = Real.sqrt η • (nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) n).v := by
      simp only [look, NesterovState.lookahead, add_sub_cancel_left]
    have h_seg := hhess _ hx'T _ hxT (by
      intro t ht0 ht1
      rw [hlk]
      exact hchord t ht0 ht1)
    have hgap'_nn : 0 ≤ f (look f η ρ (⟨x₀, 0⟩ : NesterovState d) n) - fStar f :=
      sub_nonneg.mpr (ciInf_le hbdd _)
    have key := frozen_step_basin G f (⟨x₀, 0⟩ : NesterovState d) n hmubar0
      hetapos hadef ha0 ha1 hrho hε_pos hε hx'T h_descent h_aim h_seg
      (hfv n) hgap'_nn (hfv (n + 1))
    rw [hsmu_eq]
    exact key
  ---- Lemma 5: coercivity -----------------------------------------------------
  have hvel : ∀ n,
      TubeInvS G f η ρ (⟨x₀, 0⟩ : NesterovState d) a ap r bd th n →
      basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n ≤ Lc * r ^ 2 →
      ‖(nesterovSeqGen f η ρ (⟨x₀, 0⟩ : NesterovState d) (n + 1)).v‖
        ≤ Kw a ap th
            * sPar G f (a * SL) (lam a) η ρ (⟨x₀, 0⟩ : NesterovState d) Lc n * SL := by
    intro n hin hn
    exact coerc_vel G hLcL hLc hSL hSLpos hetaLc hmu hth0' hth hmubar hadef ha1
      hapdef rfl hrho hS hf_diff hf_lip hbdd hQG (hfv n) hin.2.2.1 hin.1
      (hsmallx n hin) (hsmallx' n hin hn) (hsegF n hin hn)
  have hdisp : ∀ n,
      TubeInvS G f η ρ (⟨x₀, 0⟩ : NesterovState d) a ap r bd th n →
      basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n ≤ Lc * r ^ 2 →
      ‖look f η ρ (⟨x₀, 0⟩ : NesterovState d) (n + 1)
          - look f η ρ (⟨x₀, 0⟩ : NesterovState d) n‖
        ≤ Kh a ap th
            * sPar G f (a * SL) (lam a) η ρ (⟨x₀, 0⟩ : NesterovState d) Lc n := by
    intro n hin hn
    exact coerc_disp G hLcL hLc hSL hSLpos hetaLc hmu hth0' hth hmubar hadef ha1
      hapdef rfl hrho hS hf_diff hf_lip hbdd hQG (hfv n) hin.2.2.1 hin.1
      (hsmallx n hin) (hsmallx' n hin hn) (hsegF n hin hn)
  have hnrm : ∀ n,
      TubeInvS G f η ρ (⟨x₀, 0⟩ : NesterovState d) a ap r bd th n →
      TubeInvS G f η ρ (⟨x₀, 0⟩ : NesterovState d) a ap r bd th (n + 1) →
      basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n ≤ Lc * r ^ 2 →
      ap * ‖G.nres (look f η ρ (⟨x₀, 0⟩ : NesterovState d) (n + 1))‖
        ≤ Ke2 a ap th
            * sPar G f (a * SL) (lam a) η ρ (⟨x₀, 0⟩ : NesterovState d) Lc n := by
    intro n hin hin1 hn
    exact coerc_nrm_ap G hLcL hLc hSL hSLpos hetaLc hmu hth0' hth hmubar hadef ha1
      hapdef rfl hrho hS hf_diff hf_lip hbdd hQG (hfv n) hin.2.2.1 hin.1 hin1.1
      (hsmallx n hin) (hsmallx' n hin hn) (hsegF n hin hn)
  ---- the per-step error bound ------------------------------------------------
  have herr : ∀ n,
      TubeInvS G f η ρ (⟨x₀, 0⟩ : NesterovState d) a ap r bd th n →
      TubeInvS G f η ρ (⟨x₀, 0⟩ : NesterovState d) a ap r bd th (n + 1) →
      basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n ≤ Lc * r ^ 2 →
      (basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ (n + 1)
        - (1 - a) * basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n) * τ ^ 2
      ≤ Lc * Real.sqrt (basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n / Lc) ^ 3
          * τ * CElin el a ap th
        + Lc * Real.sqrt (basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n / Lc) ^ 4
          * CEquad el a ap th := by
    intro n hin hin1 hn
    have hs : 0 ≤ Real.sqrt (basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n / Lc) :=
      Real.sqrt_nonneg _
    have hLnEq : basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n
        = Lc * Real.sqrt (basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n / Lc) ^ 2 :=
      (Lc_mul_sq_sqrt hLc (hLnn n)).symm
    have hvel' := hvel n hin hn
    have hdisp' := hdisp n hin hn
    have hnrm' := hnrm n hin hin1 hn
    simp only [sPar] at hvel' hdisp' hnrm'
    -- the two projections stay within `ω`, so the *local* (R2) applies
    have hsr : Real.sqrt (basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n / Lc) ≤ r :=
      sqrt_div_le hLc hr hn
    have hclose : ‖G.proj (look f η ρ (⟨x₀, 0⟩ : NesterovState d) (n + 1))
        - G.proj (look f η ρ (⟨x₀, 0⟩ : NesterovState d) n)‖ < ω := by
      have hKh0 : (0:ℝ) ≤ Kh a ap th := hKh
      have h1 := hlipn n hin hin1
      have h2 : ‖look f η ρ (⟨x₀, 0⟩ : NesterovState d) (n + 1)
          - look f η ρ (⟨x₀, 0⟩ : NesterovState d) n‖ ≤ 29.25 * r := by
        refine le_trans hdisp' ?_
        have hA : Kh a ap th * Real.sqrt
            (basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n / Lc)
            ≤ 29.25 * Real.sqrt
              (basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n / Lc) :=
          mul_le_mul_of_nonneg_right hC.kh hs
        have hB : (29.25:ℝ) * Real.sqrt
            (basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n / Lc) ≤ 29.25 * r :=
          mul_le_mul_of_nonneg_left hsr (by norm_num)
        linarith
      have h3 : el * ‖look f η ρ (⟨x₀, 0⟩ : NesterovState d) (n + 1)
          - look f η ρ (⟨x₀, 0⟩ : NesterovState d) n‖ ≤ 2 * (29.25 * r) := by
        have hA : el * ‖look f η ρ (⟨x₀, 0⟩ : NesterovState d) (n + 1)
            - look f η ρ (⟨x₀, 0⟩ : NesterovState d) n‖ ≤ el * (29.25 * r) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
        have hB : el * (29.25 * r) ≤ 2 * (29.25 * r) :=
          mul_le_mul_of_nonneg_right hel2 (by linarith)
        linarith
      have h4 : 84 * r ≤ ω := by
        have : ap * ω ≤ 1 * ω := mul_le_mul_of_nonneg_right hap1 hω.le
        linarith [hdom]
      linarith
    have key := step_err_bound G hvar hin.1 hin1.1 hLc hs hSL hSLpos.le hLnEq
      (hfv (n + 1)) hlam ha0' hap0 (by linarith) hsth0 hasth
      (Ke2_pos ha0' ha1 hap0 hth1).le hKh hKw rfl
      (hlipn n hin hin1) hclose (hfrozen n hin hn) hvel' hdisp' hnrm'
    simp only [CElin, CEquad, Cdelta]
    exact key
  ---- the induction -----------------------------------------------------------
  have main := basin_decay_with_invariant_budget
    (Lyap := basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩)
    (Err := fun n => basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ (n + 1)
      - (1 - a) * basinLyap G f (a * SL) (lam a) η ρ ⟨x₀, 0⟩ n)
    (Inv := fun n => TubeInvS G f η ρ ⟨x₀, 0⟩ a ap r bd th n)
    (Lc := Lc) (r := r) (tau := τ) (CE := CE el a ap th) (CEl := CElin el a ap th)
    (Q := CEquad el a ap th)
    (th := th) (a := a)
    hLc hr hτ rfl (CE_pos hel ha0' ha1 hap0 hth1) hQnn
    hrad hth0' hth ha0' ha1.le
    hbudget hL0 hLnn hInv0 hInvStep (fun n _ _ _ => by linarith) herr
  exact fun n => ⟨(main n).1.1, (main n).1.2.2.1, (main n).2⟩

/-! ## Corollaries -/

end Basin

end
