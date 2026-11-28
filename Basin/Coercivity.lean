import Basin.MainTheorem
import Basin.Smooth
import Basin.GWArith

/-!
# Lemma 5 (coercivity) in the moving frame

Everything the assembly assumes about the *size* of the iterates is
proved here, with the `O(1)` constants of `Basin/Constants.lean`.
-/

noncomputable section

open scoped NNReal

namespace Basin

variable {d : ℕ} {S : Set (E d)} {τ ω : ℝ}

/-! ## Scalar preliminaries -/

/-- `√((A+B)² + C²) ≤ √(A²+C²) + B` for `A, B ≥ 0`. -/
theorem sqrt_add_sq_add_sq_le {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.sqrt ((A + B) ^ 2 + C ^ 2) ≤ Real.sqrt (A ^ 2 + C ^ 2) + B := by
  have hnn : (0:ℝ) ≤ A ^ 2 + C ^ 2 := by positivity
  have hs : Real.sqrt (A ^ 2 + C ^ 2) ^ 2 = A ^ 2 + C ^ 2 := Real.sq_sqrt hnn
  have h1 : A ≤ Real.sqrt (A ^ 2 + C ^ 2) := by
    calc A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA).symm
      _ ≤ Real.sqrt (A ^ 2 + C ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg C])
  have key : (A + B) ^ 2 + C ^ 2 ≤ (Real.sqrt (A ^ 2 + C ^ 2) + B) ^ 2 := by
    nlinarith [h1, hB, hs]
  calc Real.sqrt ((A + B) ^ 2 + C ^ 2)
      ≤ Real.sqrt ((Real.sqrt (A ^ 2 + C ^ 2) + B) ^ 2) := Real.sqrt_le_sqrt key
    _ = Real.sqrt (A ^ 2 + C ^ 2) + B :=
        Real.sqrt_sq (by positivity)

/-! ## (a) The two summands of `Λ` are individually controlled -/

/-- `‖Q v‖ ≤ √(Λ/λ)`. -/
theorem norm_tang_le_of_lyapB {Q : E d →L[ℝ] E d} {smu lamv fv Ln : ℝ} {v e : E d}
    (hlam : 0 < lamv) (hfv : 0 ≤ fv)
    (hLn : lyapB Q smu lamv fv v e ≤ Ln) :
    ‖Q v‖ ≤ Real.sqrt (Ln / lamv) := by
  have h : lamv * ‖Q v‖ ^ 2 ≤ Ln := by
    simp only [lyapB] at hLn
    nlinarith [sq_nonneg ‖(v - Q v) + smu • e‖]
  have h2 : ‖Q v‖ ^ 2 ≤ Ln / lamv := by
    rw [le_div_iff₀ hlam]; nlinarith
  calc ‖Q v‖ = Real.sqrt (‖Q v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (Ln / lamv) := Real.sqrt_le_sqrt h2

/-- `‖Q^⊥v + √μ̄ e‖ ≤ √(2Λ)`. -/
theorem norm_aux_le_of_lyapB {Q : E d →L[ℝ] E d} {smu lamv fv Ln : ℝ} {v e : E d}
    (hlam : 0 ≤ lamv) (hfv : 0 ≤ fv)
    (hLn : lyapB Q smu lamv fv v e ≤ Ln) :
    ‖(v - Q v) + smu • e‖ ≤ Real.sqrt (2 * Ln) := by
  have h : ‖(v - Q v) + smu • e‖ ^ 2 ≤ 2 * Ln := by
    simp only [lyapB] at hLn
    nlinarith [mul_nonneg hlam (sq_nonneg ‖Q v‖)]
  calc ‖(v - Q v) + smu • e‖ = Real.sqrt (‖(v - Q v) + smu • e‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (2 * Ln) := Real.sqrt_le_sqrt h

/-! ## (b) The raw velocity bound -/

/-- **(b)** `‖v‖ ≤ β√Λ + √μ̄·‖e‖`, from Pythagoras in the moving frame. -/
theorem norm_vel_le_beta (G : ReachFrame S τ ω) {a smu fv Ln : ℝ} {x v : E d}
    (hx : x ∈ halfTube S ω) (ha0 : 0 ≤ a) (ha1 : a < 1) (hsmu : 0 ≤ smu)
    (hfv : 0 ≤ fv)
    (hLn : lyapB (G.tang (G.proj x)) smu (lam a) fv v (G.nres x) ≤ Ln) :
    ‖v‖ ≤ beta a * Real.sqrt Ln + smu * ‖G.nres x‖ := by
  have hlam : 0 < lam a := lam_pos ha0 ha1
  have hLn0 : 0 ≤ Ln := le_trans (lyapB_nonneg hlam.le hfv) hLn
  set Q := G.tang (G.proj x) with hQ
  set e := G.nres x with he
  set u : E d := (v - Q v) + smu • e with hu
  have hA : ‖u‖ ≤ Real.sqrt (2 * Ln) := norm_aux_le_of_lyapB hlam.le hfv hLn
  have hC : ‖Q v‖ ≤ Real.sqrt (Ln / lam a) := norm_tang_le_of_lyapB hlam hfv hLn
  have hpyth : ‖v‖ ^ 2 = ‖Q v‖ ^ 2 + ‖v - Q v‖ ^ 2 := G.tang_ortho (G.proj_mem x hx) v
  have hvQ : v - Q v = u - smu • e := by rw [hu]; abel
  have hsub : ‖v - Q v‖ ≤ ‖u‖ + smu * ‖e‖ := by
    rw [hvQ]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsmu]
  -- `‖v‖ ≤ √((‖u‖+smu‖e‖)² + ‖Qv‖²)`
  have hstep1 : ‖v‖ ≤ Real.sqrt ((‖u‖ + smu * ‖e‖) ^ 2 + ‖Q v‖ ^ 2) := by
    have hsq : ‖v‖ ^ 2 ≤ (‖u‖ + smu * ‖e‖) ^ 2 + ‖Q v‖ ^ 2 := by
      have h0 : 0 ≤ ‖v - Q v‖ := norm_nonneg _
      nlinarith [hpyth, hsub, h0]
    calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hsq
  have hBnn : 0 ≤ smu * ‖e‖ := mul_nonneg hsmu (norm_nonneg _)
  have hstep2 := sqrt_add_sq_add_sq_le (A := ‖u‖) (B := smu * ‖e‖) (C := ‖Q v‖)
    (norm_nonneg _) hBnn
  -- `‖u‖² + ‖Qv‖² ≤ Λ(2 + 1/λ)`
  have hbound : ‖u‖ ^ 2 + ‖Q v‖ ^ 2 ≤ Ln * (2 + 1 / lam a) := by
    have h1 : ‖u‖ ^ 2 ≤ 2 * Ln := by
      have := Real.sq_sqrt (by linarith : (0:ℝ) ≤ 2 * Ln)
      nlinarith [hA, norm_nonneg u, Real.sqrt_nonneg (2 * Ln)]
    have h2 : ‖Q v‖ ^ 2 ≤ Ln / lam a := by
      have := Real.sq_sqrt (by positivity : (0:ℝ) ≤ Ln / lam a)
      nlinarith [hC, norm_nonneg (Q v), Real.sqrt_nonneg (Ln / lam a)]
    have : Ln / lam a = Ln * (1 / lam a) := by ring
    linarith [this ▸ h2]
  have hstep3 : Real.sqrt (‖u‖ ^ 2 + ‖Q v‖ ^ 2) ≤ beta a * Real.sqrt Ln := by
    calc Real.sqrt (‖u‖ ^ 2 + ‖Q v‖ ^ 2) ≤ Real.sqrt (Ln * (2 + 1 / lam a)) :=
          Real.sqrt_le_sqrt hbound
      _ = Real.sqrt Ln * Real.sqrt (2 + 1 / lam a) := Real.sqrt_mul hLn0 _
      _ = beta a * Real.sqrt Ln := by rw [beta]; ring
  linarith [hstep1, hstep2, hstep3]

/-! ## (c) The normal error, from quadratic growth -/

/-- `x'_n = x_n + √η v_n`. -/
theorem look_eq (f : E d → ℝ) (η ρ : ℝ) (s₀ : NesterovState d) (n : ℕ) :
    look f η ρ s₀ n
      = (nesterovSeqGen f η ρ s₀ n).x + Real.sqrt η • (nesterovSeqGen f η ρ s₀ n).v :=
  rfl

/-- **(c)** `‖e_n‖ ≤ Kₑ·√(Λ_n/μ)`.  Quadratic growth converts the Lyapunov value
into a distance to `S`; the look-ahead shift is absorbed by `a < 1`. -/
theorem norm_nres_le_Ke (G : ReachFrame S τ ω) {f : E d → ℝ}
    {η ρ Lc SL μ mubar a ap th smu : ℝ} {s₀ : NesterovState d} {n : ℕ}
    (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL) (hetaLc : η * Lc = 1)
    (hmu : 0 < μ) (_hth0 : 0 ≤ th) (_hth : th ≤ 1 / 2) (_hmubar : mubar = (1 - th) * μ)
    (hadef : a = Real.sqrt (mubar * η)) (ha1 : a < 1)
    (hapdef : ap = Real.sqrt (μ * η)) (hsmudef : smu = a * SL)
    (hQG : ∀ y ∈ halfTube S ω, 5 * μ / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f)
    (hfv : 0 ≤ f (nesterovSeqGen f η ρ s₀ n).x - fStar f)
    (hxT : (nesterovSeqGen f η ρ s₀ n).x ∈ halfTube S ω)
    (hx'T : look f η ρ s₀ n ∈ halfTube S ω) :
    ‖G.nres (look f η ρ s₀ n)‖
      ≤ Ke a ap * Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n / μ) := by
  -- parameter algebra
  have hetapos : 0 < η := by nlinarith
  have heta : η = 1 / Lc := by field_simp; linear_combination hetaLc
  have hsqeta : Real.sqrt η = 1 / SL := by
    have hq : η = (1 / SL) ^ 2 := by rw [heta, ← hSL]; field_simp
    rw [hq, Real.sqrt_sq (by positivity)]
  have ha0 : 0 ≤ a := by rw [hadef]; exact Real.sqrt_nonneg _
  have hap0 : 0 ≤ ap := by rw [hapdef]; exact Real.sqrt_nonneg _
  have hsmu0 : 0 ≤ smu := by rw [hsmudef]; positivity
  have hapSL : ap * SL = Real.sqrt μ := by
    rw [hapdef, Real.sqrt_mul hmu.le, hsqeta]; field_simp
  have hsqeta_smu : Real.sqrt η * smu = a := by rw [hsmudef, hsqeta]; field_simp
  -- abbreviations
  have hlam : 0 < lam a := lam_pos ha0 ha1
  set Ln := basinLyap G f smu (lam a) η ρ s₀ n with hLndef
  have hLn0 : 0 ≤ Ln := lyapB_nonneg hlam.le hfv
  have hgapLn : f (nesterovSeqGen f η ρ s₀ n).x - fStar f ≤ Ln := le_lyapB hlam.le
  set v := (nesterovSeqGen f η ρ s₀ n).v with hvdef
  set e := G.nres (look f η ρ s₀ n) with hedef
  -- (b)
  have hb : ‖v‖ ≤ beta a * Real.sqrt Ln + smu * ‖e‖ :=
    norm_vel_le_beta G hx'T ha0 ha1 hsmu0 hfv (le_of_eq rfl)
  -- quadratic growth at `x_n`
  have hqg : Metric.infDist (nesterovSeqGen f η ρ s₀ n).x S
      ≤ Real.sqrt (12 / 5 * Ln / μ) := by
    have h1 := hQG _ hxT
    have h2 : Metric.infDist (nesterovSeqGen f η ρ s₀ n).x S ^ 2 ≤ 12 / 5 * Ln / μ := by
      rw [le_div_iff₀ hmu]; nlinarith
    calc Metric.infDist (nesterovSeqGen f η ρ s₀ n).x S
        = Real.sqrt (Metric.infDist (nesterovSeqGen f η ρ s₀ n).x S ^ 2) :=
          (Real.sqrt_sq Metric.infDist_nonneg).symm
      _ ≤ _ := Real.sqrt_le_sqrt h2
  -- the look-ahead shift
  have hdist : Metric.infDist (look f η ρ s₀ n) S
      ≤ Metric.infDist (nesterovSeqGen f η ρ s₀ n).x S + Real.sqrt η * ‖v‖ := by
    have h := Metric.infDist_le_infDist_add_dist (x := look f η ρ s₀ n)
      (y := (nesterovSeqGen f η ρ s₀ n).x) (s := S)
    rw [dist_eq_norm, look_eq] at h
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg η)] using! h
  have hne : ‖e‖ = Metric.infDist (look f η ρ s₀ n) S := G.norm_nres_eq _ hx'T
  -- solve for `‖e‖`
  have hsqeta0 : (0:ℝ) ≤ Real.sqrt η := Real.sqrt_nonneg _
  have hkey : (1 - a) * ‖e‖
      ≤ Real.sqrt (12 / 5 * Ln / μ) + 1 / SL * (beta a * Real.sqrt Ln) := by
    have h1 : Real.sqrt η * ‖v‖ ≤ Real.sqrt η * (beta a * Real.sqrt Ln + smu * ‖e‖) :=
      mul_le_mul_of_nonneg_left hb hsqeta0
    have h2 : Real.sqrt η * (beta a * Real.sqrt Ln + smu * ‖e‖)
        = 1 / SL * (beta a * Real.sqrt Ln) + a * ‖e‖ := by
      rw [show Real.sqrt η * (beta a * Real.sqrt Ln + smu * ‖e‖)
            = Real.sqrt η * (beta a * Real.sqrt Ln) + (Real.sqrt η * smu) * ‖e‖ from by ring,
        hsqeta_smu, hsqeta]
    rw [← hne] at hdist
    linarith [hdist, hqg, h1, h2]
  -- rewrite both sides through `t = √(Λ/μ)`
  set t := Real.sqrt (Ln / μ) with htdef
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htmu : t * Real.sqrt μ = Real.sqrt Ln := by
    rw [htdef, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  -- `c_g = √(12/5)` is exactly the constant Lemma 3 (growth bound) delivers: no slack here.
  have hA : Real.sqrt (12 / 5 * Ln / μ) = cg * t := by
    rw [htdef, cg, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 12 / 5)]
    congr 1; ring
  have hB : 1 / SL * (beta a * Real.sqrt Ln) = beta a * ap * t := by
    rw [← htmu, ← hapSL]; field_simp
  rw [hA, hB] at hkey
  rw [Ke, div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0:ℝ) < 1 - a)]
  nlinarith [hkey, ht0]

/-! ## (d) The velocity -/

/-- **(d)** `‖v_n‖ ≤ K_v·√Λ_n`. -/
theorem norm_vel_le_Kv (G : ReachFrame S τ ω) {f : E d → ℝ}
    {η ρ Lc SL μ mubar a ap th smu : ℝ} {s₀ : NesterovState d} {n : ℕ}
    (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL) (hetaLc : η * Lc = 1)
    (hmu : 0 < μ) (hth0 : 0 ≤ th) (hth : th ≤ 1 / 2) (hmubar : mubar = (1 - th) * μ)
    (hadef : a = Real.sqrt (mubar * η)) (ha1 : a < 1)
    (hapdef : ap = Real.sqrt (μ * η)) (hsmudef : smu = a * SL)
    (hQG : ∀ y ∈ halfTube S ω, 5 * μ / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f)
    (hfv : 0 ≤ f (nesterovSeqGen f η ρ s₀ n).x - fStar f)
    (hxT : (nesterovSeqGen f η ρ s₀ n).x ∈ halfTube S ω)
    (hx'T : look f η ρ s₀ n ∈ halfTube S ω) :
    ‖(nesterovSeqGen f η ρ s₀ n).v‖
      ≤ Kv a ap th * Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n) := by
  have hetapos : 0 < η := by nlinarith
  have heta : η = 1 / Lc := by field_simp; linear_combination hetaLc
  have hsqeta : Real.sqrt η = 1 / SL := by
    have hq : η = (1 / SL) ^ 2 := by rw [heta, ← hSL]; field_simp
    rw [hq, Real.sqrt_sq (by positivity)]
  have ha0 : 0 ≤ a := by rw [hadef]; exact Real.sqrt_nonneg _
  have hap0 : 0 ≤ ap := by rw [hapdef]; exact Real.sqrt_nonneg _
  have hsmu0 : 0 ≤ smu := by rw [hsmudef]; positivity
  have hmubar0 : (0:ℝ) ≤ mubar := by rw [hmubar]; nlinarith
  have hsmu_eq : smu = Real.sqrt (1 - th) * Real.sqrt μ := by
    rw [hsmudef, hadef, Real.sqrt_mul hmubar0, hsqeta, hmubar,
      Real.sqrt_mul (by linarith : (0:ℝ) ≤ 1 - th)]
    field_simp
  have hlam : 0 < lam a := lam_pos ha0 ha1
  set Ln := basinLyap G f smu (lam a) η ρ s₀ n with hLndef
  have hLn0 : 0 ≤ Ln := lyapB_nonneg hlam.le hfv
  set e := G.nres (look f η ρ s₀ n) with hedef
  have hb : ‖(nesterovSeqGen f η ρ s₀ n).v‖ ≤ beta a * Real.sqrt Ln + smu * ‖e‖ :=
    norm_vel_le_beta G hx'T ha0 ha1 hsmu0 hfv (le_of_eq rfl)
  have hc : ‖e‖ ≤ Ke a ap * Real.sqrt (Ln / μ) :=
    norm_nres_le_Ke G hLc hSL hSLpos hetaLc hmu hth0 hth hmubar hadef ha1 hapdef
      hsmudef hQG hfv hxT hx'T
  have hqmu : Real.sqrt (Ln / μ) * Real.sqrt μ = Real.sqrt Ln := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hKe0 : (0:ℝ) ≤ Ke a ap := (Ke_pos ha0 ha1 hap0).le
  have hstep : smu * ‖e‖ ≤ Real.sqrt (1 - th) * Ke a ap * Real.sqrt Ln := by
    calc smu * ‖e‖ ≤ smu * (Ke a ap * Real.sqrt (Ln / μ)) :=
          mul_le_mul_of_nonneg_left hc hsmu0
      _ = Real.sqrt (1 - th) * Ke a ap * (Real.sqrt (Ln / μ) * Real.sqrt μ) := by
          rw [hsmu_eq]; ring
      _ = Real.sqrt (1 - th) * Ke a ap * Real.sqrt Ln := by rw [hqmu]
  rw [Kv]
  nlinarith [hb, hstep]

/-! ## (e) The gradient at the look-ahead point -/

set_option maxHeartbeats 1000000 in
-- the coercivity chain instantiates many opaque constants; raise the budget
/-- **(e)** `‖g_n‖ ≤ K_g·√(L·Λ_n)`.  The quadratic upper bound transports the
Lyapunov value from `x_n` to `x'_n`, and the descent bound
`‖∇f‖² ≤ 2L(f-f⋆)` converts it into a gradient bound. -/
theorem norm_grad_le_Kg (G : ReachFrame S τ ω) {f : E d → ℝ} {L : ℝ≥0}
    {η ρ Lc SL μ mubar a ap th smu : ℝ} {s₀ : NesterovState d} {n : ℕ}
    (hLcL : Lc = (L : ℝ))
    (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL) (hetaLc : η * Lc = 1)
    (hmu : 0 < μ) (hth0 : 0 ≤ th) (hth : th ≤ 1 / 2) (hmubar : mubar = (1 - th) * μ)
    (hadef : a = Real.sqrt (mubar * η)) (ha1 : a < 1)
    (hapdef : ap = Real.sqrt (μ * η)) (hsmudef : smu = a * SL)
    (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    (hbdd : BddBelow (Set.range f))
    (hQG : ∀ y ∈ halfTube S ω, 5 * μ / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f)
    (hfv : 0 ≤ f (nesterovSeqGen f η ρ s₀ n).x - fStar f)
    (hxT : (nesterovSeqGen f η ρ s₀ n).x ∈ halfTube S ω)
    (hx'T : look f η ρ s₀ n ∈ halfTube S ω)
    (hsmallx : ‖G.nres (nesterovSeqGen f η ρ s₀ n).x‖ < ω / 4)
    (hsmallx' : ‖G.nres (look f η ρ s₀ n)‖ < ω / 4)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (nesterovSeqGen f η ρ s₀ n).x + t • (Real.sqrt η • (nesterovSeqGen f η ρ s₀ n).v)
        ∈ halfTube S ω) :
    ‖gradient f (look f η ρ s₀ n)‖
      ≤ Kg a ap th * Real.sqrt (Lc * basinLyap G f smu (lam a) η ρ s₀ n) := by
  have hLpos : 0 < (L : ℝ) := hLcL ▸ hLc
  have hetapos : 0 < η := by nlinarith
  have heta : η = 1 / Lc := by field_simp; linear_combination hetaLc
  have hsqeta : Real.sqrt η = 1 / SL := by
    have hq : η = (1 / SL) ^ 2 := by rw [heta, ← hSL]; field_simp
    rw [hq, Real.sqrt_sq (by positivity)]
  have ha0 : 0 ≤ a := by rw [hadef]; exact Real.sqrt_nonneg _
  have hap0 : 0 ≤ ap := by rw [hapdef]; exact Real.sqrt_nonneg _
  have hth1 : th ≤ 1 := by linarith
  have hlam : 0 < lam a := lam_pos ha0 ha1
  have hKv0 : (0:ℝ) ≤ Kv a ap th := (Kv_pos ha0 ha1 hap0 hth1).le
  set Ln := basinLyap G f smu (lam a) η ρ s₀ n with hLndef
  have hLn0 : 0 ≤ Ln := lyapB_nonneg hlam.le hfv
  have hgapLn : f (nesterovSeqGen f η ρ s₀ n).x - fStar f ≤ Ln := le_lyapB hlam.le
  set sL := Real.sqrt Ln with hsLdef
  have hsL0 : 0 ≤ sL := Real.sqrt_nonneg _
  have hsL2 : sL ^ 2 = Ln := Real.sq_sqrt hLn0
  -- the velocity, from (d)
  have hv : ‖(nesterovSeqGen f η ρ s₀ n).v‖ ≤ Kv a ap th * sL :=
    norm_vel_le_Kv G hLc hSL hSLpos hetaLc hmu hth0 hth hmubar hadef ha1 hapdef
      hsmudef hQG hfv hxT hx'T
  -- the descent bound at `x_n`
  have hgx : ‖gradient f (nesterovSeqGen f η ρ s₀ n).x‖ ≤ Real.sqrt 2 * SL * sL := by
    refine le_of_sq_le_sq' (norm_nonneg _) (by positivity) ?_
    have hsq : (Real.sqrt 2 * SL * sL) ^ 2 = 2 * Lc * Ln := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), hSL, hsL2]
    rw [hsq]
    have h := grad_sq_le_two_L_gap G f L hLpos hS hf_diff hf_lip hbdd _ hxT hsmallx
    rw [← hLcL] at h
    have hmul : 2 * Lc * (f (nesterovSeqGen f η ρ s₀ n).x - fStar f) ≤ 2 * Lc * Ln :=
      mul_le_mul_of_nonneg_left hgapLn (by linarith)
    linarith [h, hmul]
  -- the quadratic upper bound between `x_n` and `x'_n`
  have hqub := lsmooth_qub f L (halfTube_isOpen S ω) hf_diff hf_lip
    (nesterovSeqGen f η ρ s₀ n).x (Real.sqrt η • (nesterovSeqGen f η ρ s₀ n).v) hxT hseg
  rw [← look_eq] at hqub
  set W : ℝ := Real.sqrt η * ‖(nesterovSeqGen f η ρ s₀ n).v‖ with hWdef
  have hW0 : 0 ≤ W := by positivity
  have hwnorm : ‖Real.sqrt η • (nesterovSeqGen f η ρ s₀ n).v‖ = W := by
    rw [hWdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg η)]
  have hinner : @inner ℝ _ _ (gradient f (nesterovSeqGen f η ρ s₀ n).x)
      (Real.sqrt η • (nesterovSeqGen f η ρ s₀ n).v)
      ≤ ‖gradient f (nesterovSeqGen f η ρ s₀ n).x‖ * W := by
    rw [← hwnorm]; exact real_inner_le_norm _ _
  have hWle : W ≤ Kv a ap th * sL / SL := by
    have hmono : (1:ℝ) / SL * ‖(nesterovSeqGen f η ρ s₀ n).v‖
        ≤ 1 / SL * (Kv a ap th * sL) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    rw [hWdef, hsqeta]
    calc (1:ℝ) / SL * ‖(nesterovSeqGen f η ρ s₀ n).v‖
        ≤ 1 / SL * (Kv a ap th * sL) := hmono
      _ = Kv a ap th * sL / SL := by ring
  -- transport the Lyapunov value to the look-ahead point
  have hgapnext : f (look f η ρ s₀ n) - fStar f
      ≤ Ln * (1 + Real.sqrt 2 * Kv a ap th + Kv a ap th ^ 2 / 2) := by
    have h1 : ‖gradient f (nesterovSeqGen f η ρ s₀ n).x‖ * W
        ≤ (Real.sqrt 2 * SL * sL) * (Kv a ap th * sL / SL) :=
      mul_le_mul hgx hWle hW0 (by positivity)
    have h1' : (Real.sqrt 2 * SL * sL) * (Kv a ap th * sL / SL)
        = Real.sqrt 2 * Kv a ap th * sL ^ 2 := by
      field_simp
    have h2 : W ^ 2 ≤ (Kv a ap th * sL / SL) ^ 2 := pow_le_pow_left₀ hW0 hWle 2
    have h2' : Lc / 2 * (Kv a ap th * sL / SL) ^ 2 = Kv a ap th ^ 2 * sL ^ 2 / 2 := by
      rw [div_pow, mul_pow, hSL]; field_simp
    rw [hwnorm, ← hLcL] at hqub
    have h3 : Lc / 2 * W ^ 2 ≤ Lc / 2 * (Kv a ap th * sL / SL) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [h1'] at h1
    rw [h2'] at h3
    rw [hsL2] at h1 h3
    linarith [hqub, hinner, h1, h3, hgapLn]
  -- the descent bound at `x'_n`
  have hKg2 : Kg a ap th ^ 2 = 2 + 2 * Real.sqrt 2 * Kv a ap th + Kv a ap th ^ 2 := by
    rw [Kg]
    exact Real.sq_sqrt (by positivity)
  have hg2 : ‖gradient f (look f η ρ s₀ n)‖ ^ 2 ≤ Kg a ap th ^ 2 * (Lc * Ln) := by
    have h := grad_sq_le_two_L_gap G f L hLpos hS hf_diff hf_lip hbdd _ hx'T hsmallx'
    rw [← hLcL] at h
    rw [hKg2]
    have hmul : 2 * Lc * (f (look f η ρ s₀ n) - fStar f)
        ≤ 2 * Lc * (Ln * (1 + Real.sqrt 2 * Kv a ap th + Kv a ap th ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hgapnext (by linarith)
    linarith [h, hmul]
  have hKg0 : (0:ℝ) ≤ Kg a ap th := (Kg_pos ha0 ha1 hap0 hth1).le
  refine le_of_sq_le_sq' (norm_nonneg _)
    (mul_nonneg hKg0 (Real.sqrt_nonneg _)) ?_
  have hrhs : (Kg a ap th * Real.sqrt (Lc * Ln)) ^ 2 = Kg a ap th ^ 2 * (Lc * Ln) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hLc.le hLn0)]
  rw [hrhs]
  exact hg2

/-! ## (f)–(g) One step of the scheme -/

/-- The vector identity behind the displacement bound. -/
theorem step_disp_aux {c η ρ : ℝ} (hc : c * c = η) (X V g : E d) :
    (X + c • V - η • g) + c • (ρ • (V - c • g)) - (X + c • V)
      = (c * ρ) • V - (η * (1 + ρ)) • g := by
  subst hc
  module

/-- **The one-step displacement identity.**
`h_n = √η ρ · v_n - η(1+ρ) · g_n`. -/
theorem look_succ_sub (f : E d → ℝ) {η : ℝ} (hη : 0 ≤ η) (ρ : ℝ)
    (s₀ : NesterovState d) (n : ℕ) :
    look f η ρ s₀ (n + 1) - look f η ρ s₀ n
      = (Real.sqrt η * ρ) • (nesterovSeqGen f η ρ s₀ n).v
        - (η * (1 + ρ)) • gradient f (look f η ρ s₀ n) := by
  simp only [look, nesterovSeqGen_succ, nesterovStep, NesterovState.lookahead]
  exact step_disp_aux (Real.mul_self_sqrt hη) _ _ _

/-- The velocity update, unfolded. -/
theorem vel_succ (f : E d → ℝ) (η ρ : ℝ) (s₀ : NesterovState d) (n : ℕ) :
    (nesterovSeqGen f η ρ s₀ (n + 1)).v
      = ρ • ((nesterovSeqGen f η ρ s₀ n).v
          - Real.sqrt η • gradient f (look f η ρ s₀ n)) := rfl

set_option maxHeartbeats 1000000 in
-- the coercivity chain instantiates many opaque constants; raise the budget
/-- **(f)** `‖h_n‖ ≤ K_h·√(Λ_n/L)`. -/
theorem norm_disp_le_Kh (G : ReachFrame S τ ω) {f : E d → ℝ} {L : ℝ≥0}
    {η ρ Lc SL μ mubar a ap th smu : ℝ} {s₀ : NesterovState d} {n : ℕ}
    (hLcL : Lc = (L : ℝ))
    (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL) (hetaLc : η * Lc = 1)
    (hmu : 0 < μ) (hth0 : 0 ≤ th) (hth : th ≤ 1 / 2) (hmubar : mubar = (1 - th) * μ)
    (hadef : a = Real.sqrt (mubar * η)) (ha1 : a < 1)
    (hapdef : ap = Real.sqrt (μ * η)) (hsmudef : smu = a * SL)
    (hrho : ρ = (1 - a) / (1 + a))
    (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    (hbdd : BddBelow (Set.range f))
    (hQG : ∀ y ∈ halfTube S ω, 5 * μ / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f)
    (hfv : 0 ≤ f (nesterovSeqGen f η ρ s₀ n).x - fStar f)
    (hxT : (nesterovSeqGen f η ρ s₀ n).x ∈ halfTube S ω)
    (hx'T : look f η ρ s₀ n ∈ halfTube S ω)
    (hsmallx : ‖G.nres (nesterovSeqGen f η ρ s₀ n).x‖ < ω / 4)
    (hsmallx' : ‖G.nres (look f η ρ s₀ n)‖ < ω / 4)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (nesterovSeqGen f η ρ s₀ n).x + t • (Real.sqrt η • (nesterovSeqGen f η ρ s₀ n).v)
        ∈ halfTube S ω) :
    ‖look f η ρ s₀ (n + 1) - look f η ρ s₀ n‖
      ≤ Kh a ap th * Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n / Lc) := by
  have hetapos : 0 < η := by nlinarith
  have heta : η = 1 / Lc := by field_simp; linear_combination hetaLc
  have hsqeta : Real.sqrt η = 1 / SL := by
    have hq : η = (1 / SL) ^ 2 := by rw [heta, ← hSL]; field_simp
    rw [hq, Real.sqrt_sq (by positivity)]
  have hsqrtLc : Real.sqrt Lc = SL := by rw [← hSL, Real.sqrt_sq hSLpos.le]
  have ha0 : 0 ≤ a := by rw [hadef]; exact Real.sqrt_nonneg _
  have hap0 : 0 ≤ ap := by rw [hapdef]; exact Real.sqrt_nonneg _
  have hth1 : th ≤ 1 := by linarith
  have hrho0 : 0 ≤ ρ := by
    rw [hrho]; exact div_nonneg (by linarith) (by linarith)
  have hrho1 : ρ ≤ 1 := by
    rw [hrho, div_le_one (by linarith)]; linarith
  have hlam : 0 < lam a := lam_pos ha0 ha1
  have hKv0 : (0:ℝ) ≤ Kv a ap th := (Kv_pos ha0 ha1 hap0 hth1).le
  have hKg0 : (0:ℝ) ≤ Kg a ap th := (Kg_pos ha0 ha1 hap0 hth1).le
  set Ln := basinLyap G f smu (lam a) η ρ s₀ n with hLndef
  have hLn0 : 0 ≤ Ln := lyapB_nonneg hlam.le hfv
  set sL := Real.sqrt Ln with hsLdef
  have hsL0 : 0 ≤ sL := Real.sqrt_nonneg _
  have hsPar : Real.sqrt (Ln / Lc) = sL / SL := by
    rw [show Ln / Lc = Ln * (1 / SL) ^ 2 by rw [← hSL]; field_simp,
      Real.sqrt_mul hLn0, Real.sqrt_sq (by positivity)]
    ring
  have hLcLn : Real.sqrt (Lc * Ln) = SL * sL := by
    rw [Real.sqrt_mul hLc.le, hsqrtLc]
  have hv : ‖(nesterovSeqGen f η ρ s₀ n).v‖ ≤ Kv a ap th * sL :=
    norm_vel_le_Kv G hLc hSL hSLpos hetaLc hmu hth0 hth hmubar hadef ha1 hapdef
      hsmudef hQG hfv hxT hx'T
  have hg : ‖gradient f (look f η ρ s₀ n)‖ ≤ Kg a ap th * (SL * sL) := by
    have := norm_grad_le_Kg G hLcL hLc hSL hSLpos hetaLc hmu hth0 hth hmubar hadef
      ha1 hapdef hsmudef hS hf_diff hf_lip hbdd hQG hfv hxT hx'T hsmallx hsmallx' hseg
    rwa [hLcLn] at this
  -- the triangle inequality on the identity
  have hnorm : ‖look f η ρ s₀ (n + 1) - look f η ρ s₀ n‖
      ≤ Real.sqrt η * ρ * ‖(nesterovSeqGen f η ρ s₀ n).v‖
        + η * (1 + ρ) * ‖gradient f (look f η ρ s₀ n)‖ := by
    rw [look_succ_sub f hetapos.le ρ s₀ n]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.sqrt η * ρ),
      abs_of_nonneg (by nlinarith : (0:ℝ) ≤ η * (1 + ρ))]
  have ht1 : Real.sqrt η * ρ * ‖(nesterovSeqGen f η ρ s₀ n).v‖
      ≤ Kv a ap th * (sL / SL) := by
    calc Real.sqrt η * ρ * ‖(nesterovSeqGen f η ρ s₀ n).v‖
        ≤ Real.sqrt η * 1 * (Kv a ap th * sL) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrho1 (Real.sqrt_nonneg η)) hv
            (norm_nonneg _) (by positivity)
      _ = Kv a ap th * (sL / SL) := by rw [hsqeta]; ring
  have ht2 : η * (1 + ρ) * ‖gradient f (look f η ρ s₀ n)‖
      ≤ 2 * Kg a ap th * (sL / SL) := by
    calc η * (1 + ρ) * ‖gradient f (look f η ρ s₀ n)‖
        ≤ η * 2 * (Kg a ap th * (SL * sL)) :=
          mul_le_mul (by nlinarith) hg (norm_nonneg _) (by positivity)
      _ = 2 * Kg a ap th * (sL / SL) := by
          rw [heta, ← hSL]; field_simp
  rw [hsPar, Kh]
  nlinarith [hnorm, ht1, ht2]

set_option maxHeartbeats 1000000 in
-- the coercivity chain instantiates many opaque constants; raise the budget
/-- **(g)** `‖v_{n+1}‖ ≤ K_w·√Λ_n`. -/
theorem norm_vel_succ_le_Kw (G : ReachFrame S τ ω) {f : E d → ℝ} {L : ℝ≥0}
    {η ρ Lc SL μ mubar a ap th smu : ℝ} {s₀ : NesterovState d} {n : ℕ}
    (hLcL : Lc = (L : ℝ))
    (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL) (hetaLc : η * Lc = 1)
    (hmu : 0 < μ) (hth0 : 0 ≤ th) (hth : th ≤ 1 / 2) (hmubar : mubar = (1 - th) * μ)
    (hadef : a = Real.sqrt (mubar * η)) (ha1 : a < 1)
    (hapdef : ap = Real.sqrt (μ * η)) (hsmudef : smu = a * SL)
    (hrho : ρ = (1 - a) / (1 + a))
    (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    (hbdd : BddBelow (Set.range f))
    (hQG : ∀ y ∈ halfTube S ω, 5 * μ / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f)
    (hfv : 0 ≤ f (nesterovSeqGen f η ρ s₀ n).x - fStar f)
    (hxT : (nesterovSeqGen f η ρ s₀ n).x ∈ halfTube S ω)
    (hx'T : look f η ρ s₀ n ∈ halfTube S ω)
    (hsmallx : ‖G.nres (nesterovSeqGen f η ρ s₀ n).x‖ < ω / 4)
    (hsmallx' : ‖G.nres (look f η ρ s₀ n)‖ < ω / 4)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (nesterovSeqGen f η ρ s₀ n).x + t • (Real.sqrt η • (nesterovSeqGen f η ρ s₀ n).v)
        ∈ halfTube S ω) :
    ‖(nesterovSeqGen f η ρ s₀ (n + 1)).v‖
      ≤ Kw a ap th * Real.sqrt (basinLyap G f smu (lam a) η ρ s₀ n / Lc) * SL := by
  have hetapos : 0 < η := by nlinarith
  have heta : η = 1 / Lc := by field_simp; linear_combination hetaLc
  have hsqeta : Real.sqrt η = 1 / SL := by
    have hq : η = (1 / SL) ^ 2 := by rw [heta, ← hSL]; field_simp
    rw [hq, Real.sqrt_sq (by positivity)]
  have hsqrtLc : Real.sqrt Lc = SL := by rw [← hSL, Real.sqrt_sq hSLpos.le]
  have ha0 : 0 ≤ a := by rw [hadef]; exact Real.sqrt_nonneg _
  have hap0 : 0 ≤ ap := by rw [hapdef]; exact Real.sqrt_nonneg _
  have hth1 : th ≤ 1 := by linarith
  have hrho0 : 0 ≤ ρ := by
    rw [hrho]; exact div_nonneg (by linarith) (by linarith)
  have hrho1 : ρ ≤ 1 := by
    rw [hrho, div_le_one (by linarith)]; linarith
  have hlam : 0 < lam a := lam_pos ha0 ha1
  have hKv0 : (0:ℝ) ≤ Kv a ap th := (Kv_pos ha0 ha1 hap0 hth1).le
  have hKg0 : (0:ℝ) ≤ Kg a ap th := (Kg_pos ha0 ha1 hap0 hth1).le
  set Ln := basinLyap G f smu (lam a) η ρ s₀ n with hLndef
  have hLn0 : 0 ≤ Ln := lyapB_nonneg hlam.le hfv
  set sL := Real.sqrt Ln with hsLdef
  have hsL0 : 0 ≤ sL := Real.sqrt_nonneg _
  have hsPar : Real.sqrt (Ln / Lc) = sL / SL := by
    rw [show Ln / Lc = Ln * (1 / SL) ^ 2 by rw [← hSL]; field_simp,
      Real.sqrt_mul hLn0, Real.sqrt_sq (by positivity)]
    ring
  have hLcLn : Real.sqrt (Lc * Ln) = SL * sL := by
    rw [Real.sqrt_mul hLc.le, hsqrtLc]
  have hv : ‖(nesterovSeqGen f η ρ s₀ n).v‖ ≤ Kv a ap th * sL :=
    norm_vel_le_Kv G hLc hSL hSLpos hetaLc hmu hth0 hth hmubar hadef ha1 hapdef
      hsmudef hQG hfv hxT hx'T
  have hg : ‖gradient f (look f η ρ s₀ n)‖ ≤ Kg a ap th * (SL * sL) := by
    have := norm_grad_le_Kg G hLcL hLc hSL hSLpos hetaLc hmu hth0 hth hmubar hadef
      ha1 hapdef hsmudef hS hf_diff hf_lip hbdd hQG hfv hxT hx'T hsmallx hsmallx' hseg
    rwa [hLcLn] at this
  have hnorm : ‖(nesterovSeqGen f η ρ s₀ (n + 1)).v‖
      ≤ ρ * (‖(nesterovSeqGen f η ρ s₀ n).v‖
        + Real.sqrt η * ‖gradient f (look f η ρ s₀ n)‖) := by
    rw [vel_succ, norm_smul, Real.norm_eq_abs, abs_of_nonneg hrho0]
    refine mul_le_mul_of_nonneg_left ?_ hrho0
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg η)]
  have ht2 : Real.sqrt η * ‖gradient f (look f η ρ s₀ n)‖ ≤ Kg a ap th * sL := by
    calc Real.sqrt η * ‖gradient f (look f η ρ s₀ n)‖
        ≤ Real.sqrt η * (Kg a ap th * (SL * sL)) :=
          mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg η)
      _ = Kg a ap th * sL := by rw [hsqeta]; field_simp
  have hsum : ‖(nesterovSeqGen f η ρ s₀ n).v‖
      + Real.sqrt η * ‖gradient f (look f η ρ s₀ n)‖ ≤ Kw a ap th * sL := by
    rw [Kw]; nlinarith [hv, ht2]
  have hsum0 : (0:ℝ) ≤ Kw a ap th * sL :=
    mul_nonneg (Kw_pos ha0 ha1 hap0 hth1).le hsL0
  rw [hsPar]
  have : Kw a ap th * (sL / SL) * SL = Kw a ap th * sL := by field_simp
  rw [this]
  calc ‖(nesterovSeqGen f η ρ s₀ (n + 1)).v‖
      ≤ ρ * (‖(nesterovSeqGen f η ρ s₀ n).v‖
        + Real.sqrt η * ‖gradient f (look f η ρ s₀ n)‖) := hnorm
    _ ≤ 1 * (Kw a ap th * sL) := by
        refine mul_le_mul hrho1 hsum (by positivity) (by norm_num)
    _ = Kw a ap th * sL := one_mul _

/-! ## The three statements the assembly consumes -/

set_option maxHeartbeats 1000000 in
-- the coercivity chain instantiates many opaque constants; raise the budget
/-- **Lemma 5, velocity.**  `‖v_{n+1}‖ ≤ K_w·s_n·√L`. -/
theorem coerc_vel (G : ReachFrame S τ ω) {f : E d → ℝ} {L : ℝ≥0}
    {η ρ Lc SL μ mubar a ap th smu : ℝ} {s₀ : NesterovState d} {n : ℕ}
    (hLcL : Lc = (L : ℝ))
    (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL) (hetaLc : η * Lc = 1)
    (hmu : 0 < μ) (hth0 : 0 ≤ th) (hth : th ≤ 1 / 2) (hmubar : mubar = (1 - th) * μ)
    (hadef : a = Real.sqrt (mubar * η)) (ha1 : a < 1)
    (hapdef : ap = Real.sqrt (μ * η)) (hsmudef : smu = a * SL)
    (hrho : ρ = (1 - a) / (1 + a))
    (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    (hbdd : BddBelow (Set.range f))
    (hQG : ∀ y ∈ halfTube S ω, 5 * μ / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f)
    (hfv : 0 ≤ f (nesterovSeqGen f η ρ s₀ n).x - fStar f)
    (hxT : (nesterovSeqGen f η ρ s₀ n).x ∈ halfTube S ω)
    (hx'T : look f η ρ s₀ n ∈ halfTube S ω)
    (hsmallx : ‖G.nres (nesterovSeqGen f η ρ s₀ n).x‖ < ω / 4)
    (hsmallx' : ‖G.nres (look f η ρ s₀ n)‖ < ω / 4)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (nesterovSeqGen f η ρ s₀ n).x + t • (Real.sqrt η • (nesterovSeqGen f η ρ s₀ n).v)
        ∈ halfTube S ω) :
    ‖(nesterovSeqGen f η ρ s₀ (n + 1)).v‖
      ≤ Kw a ap th * sPar G f smu (lam a) η ρ s₀ Lc n * SL :=
  norm_vel_succ_le_Kw G hLcL hLc hSL hSLpos hetaLc hmu hth0 hth hmubar hadef ha1
    hapdef hsmudef hrho hS hf_diff hf_lip hbdd hQG hfv hxT hx'T hsmallx hsmallx' hseg

set_option maxHeartbeats 1000000 in
-- the coercivity chain instantiates many opaque constants; raise the budget
/-- **Lemma 5, displacement.**  `‖x'_{n+1} - x'_n‖ ≤ K_h·s_n`. -/
theorem coerc_disp (G : ReachFrame S τ ω) {f : E d → ℝ} {L : ℝ≥0}
    {η ρ Lc SL μ mubar a ap th smu : ℝ} {s₀ : NesterovState d} {n : ℕ}
    (hLcL : Lc = (L : ℝ))
    (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL) (hetaLc : η * Lc = 1)
    (hmu : 0 < μ) (hth0 : 0 ≤ th) (hth : th ≤ 1 / 2) (hmubar : mubar = (1 - th) * μ)
    (hadef : a = Real.sqrt (mubar * η)) (ha1 : a < 1)
    (hapdef : ap = Real.sqrt (μ * η)) (hsmudef : smu = a * SL)
    (hrho : ρ = (1 - a) / (1 + a))
    (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    (hbdd : BddBelow (Set.range f))
    (hQG : ∀ y ∈ halfTube S ω, 5 * μ / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f)
    (hfv : 0 ≤ f (nesterovSeqGen f η ρ s₀ n).x - fStar f)
    (hxT : (nesterovSeqGen f η ρ s₀ n).x ∈ halfTube S ω)
    (hx'T : look f η ρ s₀ n ∈ halfTube S ω)
    (hsmallx : ‖G.nres (nesterovSeqGen f η ρ s₀ n).x‖ < ω / 4)
    (hsmallx' : ‖G.nres (look f η ρ s₀ n)‖ < ω / 4)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (nesterovSeqGen f η ρ s₀ n).x + t • (Real.sqrt η • (nesterovSeqGen f η ρ s₀ n).v)
        ∈ halfTube S ω) :
    ‖look f η ρ s₀ (n + 1) - look f η ρ s₀ n‖
      ≤ Kh a ap th * sPar G f smu (lam a) η ρ s₀ Lc n :=
  norm_disp_le_Kh G hLcL hLc hSL hSLpos hetaLc hmu hth0 hth hmubar hadef ha1
    hapdef hsmudef hrho hS hf_diff hf_lip hbdd hQG hfv hxT hx'T hsmallx hsmallx' hseg

set_option maxHeartbeats 1000000 in
-- the coercivity chain instantiates many opaque constants; raise the budget
/-- **Lemma 5, normal error (sharp form).**  `a'‖e_{n+1}‖ ≤ (Kₑ + K_h a')·s_n`,
with the *undamped* `a' = √(μ/L)` on the left.  This is the last bound of the paper's Lemma 5.
The undamped `a'` matters twice: it is what puts the factor `1/√2 = a/a'` in
front of the `ξ` group of `C_δ`, and it is what keeps the domain entry of the
basin radius at `4Kₑ` rather than `4√2 Kₑ'`. -/
theorem coerc_nrm_ap (G : ReachFrame S τ ω) {f : E d → ℝ} {L : ℝ≥0}
    {η ρ Lc SL μ mubar a ap th smu : ℝ} {s₀ : NesterovState d} {n : ℕ}
    (hLcL : Lc = (L : ℝ))
    (hLc : 0 < Lc) (hSL : SL ^ 2 = Lc) (hSLpos : 0 < SL) (hetaLc : η * Lc = 1)
    (hmu : 0 < μ) (hth0 : 0 ≤ th) (hth : th ≤ 1 / 2) (hmubar : mubar = (1 - th) * μ)
    (hadef : a = Real.sqrt (mubar * η)) (ha1 : a < 1)
    (hapdef : ap = Real.sqrt (μ * η)) (hsmudef : smu = a * SL)
    (hrho : ρ = (1 - a) / (1 + a))
    (hS : S = argminSet f)
    (hf_diff : DifferentiableOn ℝ f (halfTube S ω))
    (hf_lip : LipschitzOnWith L (gradient f) (halfTube S ω))
    (hbdd : BddBelow (Set.range f))
    (hQG : ∀ y ∈ halfTube S ω, 5 * μ / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f)
    (hfv : 0 ≤ f (nesterovSeqGen f η ρ s₀ n).x - fStar f)
    (hxT : (nesterovSeqGen f η ρ s₀ n).x ∈ halfTube S ω)
    (hx'T : look f η ρ s₀ n ∈ halfTube S ω)
    (hx'T1 : look f η ρ s₀ (n + 1) ∈ halfTube S ω)
    (hsmallx : ‖G.nres (nesterovSeqGen f η ρ s₀ n).x‖ < ω / 4)
    (hsmallx' : ‖G.nres (look f η ρ s₀ n)‖ < ω / 4)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (nesterovSeqGen f η ρ s₀ n).x + t • (Real.sqrt η • (nesterovSeqGen f η ρ s₀ n).v)
        ∈ halfTube S ω) :
    ap * ‖G.nres (look f η ρ s₀ (n + 1))‖
      ≤ (Ke a ap + Kh a ap th * ap) * sPar G f smu (lam a) η ρ s₀ Lc n := by
  have hetapos : 0 < η := by nlinarith
  have heta : η = 1 / Lc := by field_simp; linear_combination hetaLc
  have hsqeta : Real.sqrt η = 1 / SL := by
    have hq : η = (1 / SL) ^ 2 := by rw [heta, ← hSL]; field_simp
    rw [hq, Real.sqrt_sq (by positivity)]
  have ha0 : 0 ≤ a := by rw [hadef]; exact Real.sqrt_nonneg _
  have hap0 : 0 ≤ ap := by rw [hapdef]; exact Real.sqrt_nonneg _
  have hth1 : th ≤ 1 := by linarith
  have hlam : 0 < lam a := lam_pos ha0 ha1
  have hKe0 : (0:ℝ) ≤ Ke a ap := (Ke_pos ha0 ha1 hap0).le
  have hKh0 : (0:ℝ) ≤ Kh a ap th := (Kh_pos ha0 ha1 hap0 hth1).le
  have hapSL : ap * SL = Real.sqrt μ := by
    rw [hapdef, Real.sqrt_mul hmu.le, hsqeta]; field_simp
  set Ln := basinLyap G f smu (lam a) η ρ s₀ n with hLndef
  have hLn0 : 0 ≤ Ln := lyapB_nonneg hlam.le hfv
  set sL := Real.sqrt Ln with hsLdef
  have hsL0 : 0 ≤ sL := Real.sqrt_nonneg _
  have hsPar : Real.sqrt (Ln / Lc) = sL / SL := by
    rw [show Ln / Lc = Ln * (1 / SL) ^ 2 by rw [← hSL]; field_simp,
      Real.sqrt_mul hLn0, Real.sqrt_sq (by positivity)]
    ring
  have hRnn : (0:ℝ) ≤ sL / SL := by positivity
  -- `a = √(1-θ)·a'`
  have haap : a = Real.sqrt (1 - th) * ap := by
    rw [hadef, hapdef, hmubar, show (1 - th) * μ * η = (1 - th) * (μ * η) by ring,
      Real.sqrt_mul (by linarith : (0:ℝ) ≤ 1 - th)]
  have hsth1 : Real.sqrt (1 - th) ≤ 1 := by
    have h := Real.sqrt_le_sqrt (by linarith : (1:ℝ) - th ≤ 1)
    simpa using h
  have hsth0 : (0:ℝ) ≤ Real.sqrt (1 - th) := Real.sqrt_nonneg _
  have haple : a ≤ ap := by
    rw [haap]
    calc Real.sqrt (1 - th) * ap ≤ 1 * ap := mul_le_mul_of_nonneg_right hsth1 hap0
      _ = ap := one_mul _
  -- (c), (f), (h)
  have hc : ‖G.nres (look f η ρ s₀ n)‖ ≤ Ke a ap * Real.sqrt (Ln / μ) :=
    norm_nres_le_Ke G hLc hSL hSLpos hetaLc hmu hth0 hth hmubar hadef ha1 hapdef
      hsmudef hQG hfv hxT hx'T
  have hf : ‖look f η ρ s₀ (n + 1) - look f η ρ s₀ n‖ ≤ Kh a ap th * (sL / SL) := by
    have := norm_disp_le_Kh G hLcL hLc hSL hSLpos hetaLc hmu hth0 hth hmubar hadef
      ha1 hapdef hsmudef hrho hS hf_diff hf_lip hbdd hQG hfv hxT hx'T hsmallx
      hsmallx' hseg
    rwa [hsPar] at this
  have hh : ‖G.nres (look f η ρ s₀ (n + 1))‖
      ≤ ‖G.nres (look f η ρ s₀ n)‖ + ‖look f η ρ s₀ (n + 1) - look f η ρ s₀ n‖ :=
    G.norm_nres_le_add _ _ hx'T hx'T1
  -- `a'·√(Λ/μ) = s`
  have hqmu : Real.sqrt (Ln / μ) * Real.sqrt μ = sL := by
    rw [hsLdef, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hapq : ap * Real.sqrt (Ln / μ) = sL / SL := by
    refine eq_div_of_mul_eq (ne_of_gt hSLpos) ?_
    calc ap * Real.sqrt (Ln / μ) * SL = Real.sqrt (Ln / μ) * (ap * SL) := by ring
      _ = Real.sqrt (Ln / μ) * Real.sqrt μ := by rw [hapSL]
      _ = sL := hqmu
  have hterm1 : ap * ‖G.nres (look f η ρ s₀ n)‖ ≤ Ke a ap * (sL / SL) := by
    calc ap * ‖G.nres (look f η ρ s₀ n)‖ ≤ ap * (Ke a ap * Real.sqrt (Ln / μ)) :=
          mul_le_mul_of_nonneg_left hc hap0
      _ = Ke a ap * (ap * Real.sqrt (Ln / μ)) := by ring
      _ = Ke a ap * (sL / SL) := by rw [hapq]
  have hterm2 : ap * ‖look f η ρ s₀ (n + 1) - look f η ρ s₀ n‖
      ≤ Kh a ap th * ap * (sL / SL) := by
    calc ap * ‖look f η ρ s₀ (n + 1) - look f η ρ s₀ n‖
        ≤ ap * (Kh a ap th * (sL / SL)) :=
          mul_le_mul_of_nonneg_left hf hap0
      _ = Kh a ap th * ap * (sL / SL) := by ring
  have hfinal : ap * ‖G.nres (look f η ρ s₀ (n + 1))‖
      ≤ ap * (‖G.nres (look f η ρ s₀ n)‖
        + ‖look f η ρ s₀ (n + 1) - look f η ρ s₀ n‖) :=
    mul_le_mul_of_nonneg_left hh hap0
  have hunused : a ≤ ap := haple
  have hunused2 : Real.sqrt (1 - th) ≤ 1 := hsth1
  have hunused3 : a = Real.sqrt (1 - th) * ap := haap
  have hunused4 : (0:ℝ) ≤ Real.sqrt (1 - th) := hsth0
  have hunused5 : (0:ℝ) ≤ a := ha0
  have hunused6 : (0:ℝ) ≤ Ke a ap := hKe0
  have hunused7 : (0:ℝ) ≤ sL / SL := hRnn
  simp only [sPar, ← hLndef, hsPar]
  nlinarith [hfinal, hterm1, hterm2]

end Basin

end
