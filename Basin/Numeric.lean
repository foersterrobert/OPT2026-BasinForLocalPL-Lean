import Basin.Constants

/-!
# the numeric values of the constants at `κ ≥ 1`

The paper's table (Appendix "The constants") records the suprema of the chain
over `κ ≥ 1`, attained at `κ = 1`:

```
K_e = 10.355   K_v = 8.805   K_g = 10.220   K_w = 19.02
K_h = 29.24    K_e' = 39.60  C_E = 5081   (at ℓ = 1.004)
```

and quotes `K_e ≤ 10.4`, `K_v ≤ 8.807`, `K_h ≤ 29.25`, `K_e' ≤ 39.60` and
`C_E ≤ 5085`.  This file proves all five, unconditionally over `κ ≥ 1` — the
paper's table is a grid check, this is the proof.  `ℓ = 1.004` is `Basin.ell`.
It also proves `paper_radius`, the fact that makes the paper's reach entry
`τ₀/(14500√κ)` legitimate.
Everything is over the whole regime

* `a' = ap ∈ (0,1]`  (equivalently `κ ≥ 1`), and
* `a ≤ 1/√2`         (which is `a = a'/√2` at the paper's `θ = 1/2`),

with `θ = 1/2`.

## The two structural simplifications

* `Kg_eq`: `K_g = √(2 + 2√2K_v + K_v²) = √2 + K_v`, because the radicand is the
  perfect square `(√2 + K_v)²`.  Hence `K_w = 2K_v + √2` and `K_h = 3K_v + 2√2`,
  and the whole chain collapses to bounds on `K_e` and `K_v`.
* `beta` is bounded by AM-GM (`Real.sqrt X ≤ (X + m²)/(2m)`) against the linear
  anchor `m = (2 + 0.753a)/(1+a)`, chosen to be near-exact at `a = 1/√2` (the
  point where the bounds are tight — `K_e' ≤ 39.60` has only `10⁻³` of slack;
  the residual loss there is `2·10⁻⁵`) and to lose at most `3·10⁻⁴` elsewhere,
  where there is room to spare.

All bounds are proved unconditionally; no `sorry`, no `native_decide`.
-/

noncomputable section

namespace Basin

open Real

/-! ## Elementary numeric facts -/

/-- AM-GM: `√X ≤ (X + m²)/(2m)` for any `m > 0`, with equality at `X = m²`. -/
theorem sqrt_le_amgm {X m : ℝ} (hX : 0 ≤ X) (hm : 0 < m) :
    Real.sqrt X ≤ (X + m ^ 2) / (2 * m) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt X - m), Real.sq_sqrt hX, Real.sqrt_nonneg X]

theorem sqrt_two_le_ub : Real.sqrt 2 ≤ 1.41421357 := by
  have h : Real.sqrt 2 ≤ Real.sqrt (1.41421357 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
  rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1.41421357)] at h

theorem lb_le_sqrt_two : (1.41421356 : ℝ) ≤ Real.sqrt 2 := by
  have h : Real.sqrt (1.41421356 ^ 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
  rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1.41421356)] at h

theorem cg_le_ub : cg ≤ 1.5492 := by
  have h : Real.sqrt (12 / 5) ≤ Real.sqrt (1.5492 ^ 2) :=
    Real.sqrt_le_sqrt (by norm_num)
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1.5492)] at h
  exact h

/-! ## The regime `κ ≥ 1`

`ap = a' = κ^{-1/2} ∈ (0,1]` and `a = a'/√2 ≤ 1/√2 ≤ 0.7071068`. -/

/-- `a = ap/√2 ≤ 0.7071068` whenever `ap ≤ 1`. -/
theorem a_le_of_ap_le_one {ap : ℝ} (_hap0 : 0 < ap) (hap1 : ap ≤ 1) :
    ap / Real.sqrt 2 ≤ 0.7071068 := by
  have h2 : (0:ℝ) < Real.sqrt 2 := by
    have := lb_le_sqrt_two; linarith
  rw [div_le_iff₀ h2]
  nlinarith [lb_le_sqrt_two]

set_option maxHeartbeats 4000000 in
-- three cubic certificates by `nlinarith`; raise the budget
/-- **The two base bounds**, from `0 < a ≤ 0.7071068` and `0 < ap ≤ 1`
(the regime `κ ≥ 1`, `θ = 1/2`):

`Kₑ ≤ 10.36`,  `K_v ≤ 8.807`,  `Kₑ + 3K_v ≤ 36.7715`.

The third is not implied by the first two — it is the combination that
`Kₑ' = Kₑ + K_h·a' = Kₑ + 3K_v + 2√2 a'` needs. -/
theorem Ke_Kv_bounds {a ap : ℝ} (ha0 : 0 < a) (haA : a ≤ 0.7071068)
    (hap0 : 0 < ap) (hap1 : ap ≤ 1) :
    Ke a ap ≤ 10.36 ∧ Kv a ap (1/2) ≤ 8.807
      ∧ Ke a ap + 3 * Kv a ap (1/2) ≤ 36.7715 := by
  have ha0' : (0:ℝ) ≤ a := ha0.le
  have ha1 : a < 1 := by linarith
  have h1ma : (0:ℝ) < 1 - a := by linarith
  have h1a : (0:ℝ) < 1 + a := by linarith
  have hd : (0:ℝ) ≤ 0.7071068 - a := by linarith
  have hn : (0:ℝ) < 2 + 0.753 * a := by nlinarith
  have hD : (0:ℝ) < 2 * (2 + 0.753 * a) * (1 + a) := by positivity
  have hlam : 0 < lam a := lam_pos ha0' ha1
  -- the AM-GM bound on `β`, cleared of denominators
  have hXeq : 2 + 1 / lam a = (2 * a ^ 2 + 2 * a + 4) / (1 + a) ^ 2 := by
    unfold lam
    field_simp
    ring
  have hXnn : (0:ℝ) ≤ 2 + 1 / lam a := by positivity
  have hm : (0:ℝ) < (2 + 0.753 * a) / (1 + a) := by positivity
  have hamgm : beta a
      ≤ (2 + 1 / lam a + ((2 + 0.753 * a) / (1 + a)) ^ 2)
        / (2 * ((2 + 0.753 * a) / (1 + a))) := sqrt_le_amgm hXnn hm
  have hrhs : (2 + 1 / lam a + ((2 + 0.753 * a) / (1 + a)) ^ 2)
        / (2 * ((2 + 0.753 * a) / (1 + a)))
      = (2 * a ^ 2 + 2 * a + 4 + (2 + 0.753 * a) ^ 2)
        / (2 * (2 + 0.753 * a) * (1 + a)) := by
    rw [hXeq]; field_simp
  rw [hrhs] at hamgm
  have hBD : beta a * (2 * (2 + 0.753 * a) * (1 + a))
      ≤ 2 * a ^ 2 + 2 * a + 4 + (2 + 0.753 * a) ^ 2 := by
    calc beta a * (2 * (2 + 0.753 * a) * (1 + a))
        ≤ ((2 * a ^ 2 + 2 * a + 4 + (2 + 0.753 * a) ^ 2)
            / (2 * (2 + 0.753 * a) * (1 + a)))
          * (2 * (2 + 0.753 * a) * (1 + a)) :=
          mul_le_mul_of_nonneg_right hamgm hD.le
      _ = 2 * a ^ 2 + 2 * a + 4 + (2 + 0.753 * a) ^ 2 :=
          div_mul_cancel₀ _ (ne_of_gt hD)
  -- the three cubic certificates on `[0, 0.7071068]`
  have e0 : (0:ℝ) ≤ (0.7071068 - a) ^ 3 := pow_nonneg hd 3
  have e1 : (0:ℝ) ≤ a * (0.7071068 - a) ^ 2 := mul_nonneg ha0' (sq_nonneg _)
  have e2 : (0:ℝ) ≤ a ^ 2 * (0.7071068 - a) := mul_nonneg (sq_nonneg _) hd
  have e3 : (0:ℝ) ≤ a ^ 3 := pow_nonneg ha0' 3
  have hP1 : 2 * a ^ 2 + 2 * a + 4 + (2 + 0.753 * a) ^ 2
      ≤ (10.36 * (1 - a) - 1.5492) * (2 * (2 + 0.753 * a) * (1 + a)) := by
    nlinarith [e0, e1, e2, e3]
  have hP2 : (2 * a ^ 2 + 2 * a + 4 + (2 + 0.753 * a) ^ 2)
        * ((1 - a) + 0.7071068)
      ≤ (8.807 * (1 - a) - 0.7071068 * 1.5492)
        * (2 * (2 + 0.753 * a) * (1 + a)) := by
    nlinarith [e0, e1, e2, e3]
  have hP3 : (2 * a ^ 2 + 2 * a + 4 + (2 + 0.753 * a) ^ 2)
        * ((1 + 3 * 0.7071068) + 3 * (1 - a))
      ≤ (36.7715 * (1 - a) - (1 + 3 * 0.7071068) * 1.5492)
        * (2 * (2 + 0.753 * a) * (1 + a)) := by
    nlinarith [e0, e1, e2, e3]
  -- the three bounds on `β`
  have hB1 : beta a ≤ 10.36 * (1 - a) - 1.5492 :=
    le_of_mul_le_mul_right (by linarith [hBD, hP1]) hD
  have hB2 : beta a * ((1 - a) + 0.7071068)
      ≤ 8.807 * (1 - a) - 0.7071068 * 1.5492 := by
    refine le_of_mul_le_mul_right ?_ hD
    have h := mul_le_mul_of_nonneg_right hBD (by linarith : (0:ℝ) ≤ (1 - a) + 0.7071068)
    nlinarith [h, hP2]
  have hB3 : beta a * ((1 + 3 * 0.7071068) + 3 * (1 - a))
      ≤ 36.7715 * (1 - a) - (1 + 3 * 0.7071068) * 1.5492 := by
    refine le_of_mul_le_mul_right ?_ hD
    have h := mul_le_mul_of_nonneg_right hBD
      (by linarith : (0:ℝ) ≤ (1 + 3 * 0.7071068) + 3 * (1 - a))
    nlinarith [h, hP3]
  -- `Kₑ`
  have hbnn : (0:ℝ) ≤ beta a := beta_nonneg a
  have hqu : cg ≤ 1.5492 := cg_le_ub
  have hKe0 : (0:ℝ) ≤ Ke a ap := (Ke_pos ha0' ha1 hap0.le).le
  have hKeval : Ke a ap * (1 - a) = cg + beta a * ap := by
    rw [Ke]; field_simp
  have hbap : beta a * ap ≤ beta a := by nlinarith
  have hKe : Ke a ap ≤ 10.36 := by
    refine le_of_mul_le_mul_right ?_ h1ma
    rw [hKeval]; linarith
  -- `K_v`
  have hsh : Real.sqrt (1 - (1:ℝ) / 2) ≤ 0.7071068 := by
    have h : Real.sqrt (1 - (1:ℝ) / 2) ≤ Real.sqrt (0.7071068 ^ 2) :=
      Real.sqrt_le_sqrt (by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 0.7071068)] at h
  have hKvle : Kv a ap (1/2) ≤ beta a + 0.7071068 * Ke a ap := by
    unfold Kv
    nlinarith [mul_le_mul_of_nonneg_right hsh hKe0]
  have hKeq : Ke a ap * (1 - a) ≤ 1.5492 + beta a := by rw [hKeval]; linarith
  have hKv : Kv a ap (1/2) ≤ 8.807 := by
    refine le_trans hKvle ?_
    refine le_of_mul_le_mul_right ?_ h1ma
    nlinarith [hKeq, hB2]
  have hsum : Ke a ap + 3 * Kv a ap (1/2) ≤ 36.7715 := by
    have hstep : Ke a ap + 3 * Kv a ap (1/2)
        ≤ (1 + 3 * 0.7071068) * Ke a ap + 3 * beta a := by nlinarith [hKvle]
    refine le_trans hstep ?_
    refine le_of_mul_le_mul_right ?_ h1ma
    nlinarith [hKeq, hB3]
  exact ⟨hKe, hKv, hsum⟩

/-! ## `K_h ≤ 29.25`, `Kₑ' ≤ 39.60`, `C_E ≤ 5085` -/

/-- **`K_h ≤ 29.25`.**  `K_h = 3K_v + 2√2 ≤ 3·8.807 + 2·1.41421357`. -/
theorem Kh_le {a ap : ℝ} (ha0 : 0 < a) (haA : a ≤ 0.7071068)
    (hap0 : 0 < ap) (hap1 : ap ≤ 1) : Kh a ap (1/2) ≤ 29.25 := by
  have ha1 : a < 1 := by linarith
  obtain ⟨-, hKv, -⟩ := Ke_Kv_bounds ha0 haA hap0 hap1
  have hKv0 : (0:ℝ) ≤ Kv a ap (1/2) :=
    (Kv_pos ha0.le ha1 hap0.le (by norm_num : (1:ℝ)/2 ≤ 1)).le
  have hs2u := sqrt_two_le_ub
  rw [Kh_eq hKv0]
  linarith

set_option maxHeartbeats 1000000 in
-- the `C_E` bound multiplies out the whole constant chain
/-- **`Kₑ' ≤ 39.60`.**  `Kₑ' = Kₑ + K_h a' ≤ Kₑ + 3K_v + 2√2 ≤ 36.7715 + 2.8285`. -/
theorem Ke2_le {a ap : ℝ} (ha0 : 0 < a) (haA : a ≤ 0.7071068)
    (hap0 : 0 < ap) (hap1 : ap ≤ 1) : Ke2 a ap (1/2) ≤ 39.60 := by
  have ha1 : a < 1 := by linarith
  have hKv0 : (0:ℝ) ≤ Kv a ap (1/2) :=
    (Kv_pos ha0.le ha1 hap0.le (by norm_num)).le
  have hKh0 : (0:ℝ) < Kh a ap (1/2) := Kh_pos ha0.le ha1 hap0.le (by norm_num)
  obtain ⟨-, -, hsum⟩ := Ke_Kv_bounds ha0 haA hap0 hap1
  have h1 : Kh a ap (1/2) * ap ≤ Kh a ap (1/2) :=
    mul_le_of_le_one_right hKh0.le hap1
  have h2 : Kh a ap (1/2) = 3 * Kv a ap (1/2) + 2 * Real.sqrt 2 := Kh_eq hKv0
  unfold Ke2
  linarith [sqrt_two_le_ub]

set_option maxHeartbeats 4000000 in
-- the `C_E` chain instantiates six opaque constants at once; raise the budget
/-- **`C_E ≤ 5085`.**  The chain
`K_w ≤ 19.0283`, `K_h ≤ 29.2495`, `Kₑ' ≤ 39.6`, `λ ≤ 4.975`, `√λ ≤ 2.230473`,
`√(1-θ) ≤ 0.7071068` gives `C_δ ≤ 1686.1` and then
`C_E ≤ 2384.6 + 2492.8 + 205.2 = 5082.6`, at `ℓ = 1.004`. -/
theorem CE_le {a ap : ℝ} (ha0 : 0 < a) (haA : a ≤ 0.7071068)
    (hap0 : 0 < ap) (hap1 : ap ≤ 1) : CE ell a ap (1/2) ≤ 5085 := by
  have ha1 : a < 1 := by linarith
  have hth : (1:ℝ)/2 ≤ 1 := by norm_num
  have hKv0 : (0:ℝ) ≤ Kv a ap (1/2) := (Kv_pos ha0.le ha1 hap0.le hth).le
  obtain ⟨hKe, hKv, hsum⟩ := Ke_Kv_bounds ha0 haA hap0 hap1
  have hs2u := sqrt_two_le_ub
  have hs2l := lb_le_sqrt_two
  have hs2pos : (0:ℝ) < Real.sqrt 2 := by linarith
  have hKw0 : (0:ℝ) < Kw a ap (1/2) := Kw_pos ha0.le ha1 hap0.le hth
  have hKh0 : (0:ℝ) < Kh a ap (1/2) := Kh_pos ha0.le ha1 hap0.le hth
  have hKe20 : (0:ℝ) < Ke2 a ap (1/2) := Ke2_pos ha0.le ha1 hap0.le hth
  have hKwb : Kw a ap (1/2) ≤ 19.0283 := by rw [Kw_eq hKv0]; linarith
  have hKhb : Kh a ap (1/2) ≤ 29.2495 := by rw [Kh_eq hKv0]; linarith
  have hKe2b : Ke2 a ap (1/2) ≤ 39.6 :=
    le_trans (Ke2_le ha0 haA hap0 hap1) (by norm_num)
  -- the three products
  have hKhKw : Kh a ap (1/2) * Kw a ap (1/2) ≤ 556.57 := by
    have := mul_le_mul hKhb hKwb hKw0.le (by norm_num : (0:ℝ) ≤ 29.2495)
    linarith [this]
  have hKhKw0 : (0:ℝ) ≤ Kh a ap (1/2) * Kw a ap (1/2) := by positivity
  have hKhKe2 : Kh a ap (1/2) * Ke2 a ap (1/2) ≤ 1158.29 := by
    have := mul_le_mul hKhb hKe2b hKe20.le (by norm_num : (0:ℝ) ≤ 29.2495)
    linarith [this]
  have hKh2 : (Kh a ap (1/2)) ^ 2 ≤ 855.54 := by
    have := mul_le_mul hKhb hKhb hKh0.le (by norm_num : (0:ℝ) ≤ 29.2495)
    nlinarith [this]
  -- `C_δ ≤ 1686.1`
  have hnum : ell * Kh a ap (1/2) * Ke2 a ap (1/2)
      + ell ^ 2 / 2 * (Kh a ap (1/2)) ^ 2 * ap ≤ 1594.12 := by
    have hap2 : (Kh a ap (1/2)) ^ 2 * ap ≤ (Kh a ap (1/2)) ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) hap1
    unfold ell
    nlinarith [hKhKe2, hKh2, hap2]
  have hnum0 : (0:ℝ) ≤ ell * Kh a ap (1/2) * Ke2 a ap (1/2)
      + ell ^ 2 / 2 * (Kh a ap (1/2)) ^ 2 * ap := by
    have h := ell_pos
    have := hKh0.le
    have := hKe20.le
    positivity
  have hsh : Real.sqrt (1 - (1:ℝ) / 2) ≤ 0.7071068 := by
    have h : Real.sqrt (1 - (1:ℝ) / 2) ≤ Real.sqrt (0.7071068 ^ 2) :=
      Real.sqrt_le_sqrt (by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 0.7071068)] at h
  have hshnn : (0:ℝ) ≤ Real.sqrt (1 - (1:ℝ) / 2) := Real.sqrt_nonneg _
  have hgroup : Real.sqrt (1 - (1:ℝ) / 2)
      * (ell * Kh a ap (1/2) * Ke2 a ap (1/2)
          + ell ^ 2 / 2 * (Kh a ap (1/2)) ^ 2 * ap) ≤ 1127.22 := by
    nlinarith [hnum, hnum0, hsh, hshnn]
  have hlin : ell * Kh a ap (1/2) * Kw a ap (1/2) ≤ 558.80 := by
    unfold ell; nlinarith [hKhKw]
  have hCd : Cdelta ell a ap (1/2) ≤ 1686.1 := by
    unfold Cdelta; linarith
  have hCd0 : (0:ℝ) < Cdelta ell a ap (1/2) :=
    Cdelta_pos one_le_ell ha0.le ha1 hap0.le hth
  -- `λ ≤ 4.975`, `√λ ≤ 2.230473`
  have hlam0 : (0:ℝ) < lam a := lam_pos ha0.le ha1
  have hlam : lam a ≤ 4.975 := by
    unfold lam
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 2 * (1 - a))]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 0.7071068 - a)
      (by linarith : (0:ℝ) ≤ a + 0.7071068 + 11.95)]
  have hsl : Real.sqrt (lam a) ≤ 2.230473 := by
    have h : Real.sqrt (lam a) ≤ Real.sqrt (2.230473 ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [hlam])
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2.230473)] at h
  have hsl0 : (0:ℝ) ≤ Real.sqrt (lam a) := Real.sqrt_nonneg _
  -- the three terms of `C_E`
  have t1 : Real.sqrt 2 * Cdelta ell a ap (1/2) ≤ 2384.6 := by
    have := mul_le_mul hs2u hCd hCd0.le (by norm_num : (0:ℝ) ≤ 1.41421357)
    linarith [this]
  have t2 : 2 * ell * Real.sqrt (lam a) * Kh a ap (1/2) * Kw a ap (1/2)
      ≤ 2492.8 := by
    have hp : Real.sqrt (lam a) * (Kh a ap (1/2) * Kw a ap (1/2))
        ≤ 2.230473 * 556.57 :=
      mul_le_mul hsl hKhKw hKhKw0 (by norm_num : (0:ℝ) ≤ 2.230473)
    unfold ell
    nlinarith [hp]
  have hq1 : (Cdelta ell a ap (1/2)) ^ 2 ≤ 1686.1 ^ 2 :=
    pow_le_pow_left₀ hCd0.le hCd 2
  have hq2 : (Kh a ap (1/2)) ^ 2 * (Kw a ap (1/2)) ^ 2 ≤ 556.57 ^ 2 := by
    have := pow_le_pow_left₀ hKhKw0 hKhKw 2
    nlinarith [this]
  have t3 : ((Cdelta ell a ap (1/2)) ^ 2 / 2
      + ell ^ 2 * lam a * (Kh a ap (1/2)) ^ 2 * (Kw a ap (1/2)) ^ 2) / 14500
      ≤ 205.2 := by
    have hp2 : lam a * ((Kh a ap (1/2)) ^ 2 * (Kw a ap (1/2)) ^ 2)
        ≤ 4.975 * 556.57 ^ 2 :=
      mul_le_mul hlam hq2 (by positivity) (by norm_num : (0:ℝ) ≤ 4.975)
    have hXnn : (0:ℝ) ≤ lam a * ((Kh a ap (1/2)) ^ 2 * (Kw a ap (1/2)) ^ 2) := by
      have := hlam0.le; positivity
    have hell2 : ell ^ 2 ≤ 1.008017 := by unfold ell; norm_num
    have hstep : ell ^ 2 * (lam a * ((Kh a ap (1/2)) ^ 2 * (Kw a ap (1/2)) ^ 2))
        ≤ 1.008017 * (4.975 * 556.57 ^ 2) := by
      calc ell ^ 2 * (lam a * ((Kh a ap (1/2)) ^ 2 * (Kw a ap (1/2)) ^ 2))
          ≤ 1.008017 * (lam a * ((Kh a ap (1/2)) ^ 2 * (Kw a ap (1/2)) ^ 2)) :=
            mul_le_mul_of_nonneg_right hell2 hXnn
        _ ≤ 1.008017 * (4.975 * 556.57 ^ 2) :=
            mul_le_mul_of_nonneg_left hp2 (by norm_num)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 14500)]
    nlinarith [hq1, hstep]
  rw [CE_eq]
  linarith

/-! ## The bounds of the paper, in the regime `κ ≥ 1`

`a' = ap = κ^{-1/2} ∈ (0,1]` and `a = a'/√2`, `θ = 1/2`. -/

theorem Ke_le_of_kappa {ap : ℝ} (hap0 : 0 < ap) (hap1 : ap ≤ 1) :
    Ke (ap / Real.sqrt 2) ap ≤ 10.36 :=
  (Ke_Kv_bounds (by positivity) (a_le_of_ap_le_one hap0 hap1) hap0 hap1).1

theorem Kv_le_of_kappa {ap : ℝ} (hap0 : 0 < ap) (hap1 : ap ≤ 1) :
    Kv (ap / Real.sqrt 2) ap (1/2) ≤ 8.807 :=
  (Ke_Kv_bounds (by positivity) (a_le_of_ap_le_one hap0 hap1) hap0 hap1).2.1

theorem Kh_le_of_kappa {ap : ℝ} (hap0 : 0 < ap) (hap1 : ap ≤ 1) :
    Kh (ap / Real.sqrt 2) ap (1/2) ≤ 29.25 :=
  Kh_le (by positivity) (a_le_of_ap_le_one hap0 hap1) hap0 hap1

theorem Ke2_le_of_kappa {ap : ℝ} (hap0 : 0 < ap) (hap1 : ap ≤ 1) :
    Ke2 (ap / Real.sqrt 2) ap (1/2) ≤ 39.60 :=
  Ke2_le (by positivity) (a_le_of_ap_le_one hap0 hap1) hap0 hap1

theorem CE_le_of_kappa {ap : ℝ} (hap0 : 0 < ap) (hap1 : ap ≤ 1) :
    CE ell (ap / Real.sqrt 2) ap (1/2) ≤ 5085 :=
  CE_le (by positivity) (a_le_of_ap_le_one hap0 hap1) hap0 hap1

/-! ## The reach entry of the basin radius

The paper's basin radius has the reach entry `τ₀/(14500√κ)`.  Two things must be
checked, and both are proved here at `θ = 1/2`, `κ ≥ 1`:

* `2√2·C_E ≤ 14500`, so that the radius entry
  `τ₀/(14500√κ)` is *at least as strong as* the budget `r·C_E ≤ θaτ₀` of (8);
* `paper_radius`: the radius entry discharges, verbatim, the three scalar
  hypotheses that `basin_paper` carries about `r` — the budget of (8), the
  absorption bound `14500r ≤ τ₀`, and the small-tube bound that makes the
  sharp (R3) constant `ℓ = 1.004` available.
-/

set_option maxHeartbeats 1000000 in
-- three scalar certificates at once; raise the budget
/-- **The reach entry of the basin radius, at `θ = 1/2` and `κ ≥ 1`.**

`r ≤ ap·τ₀/14500` (which is `r ≤ τ₀/(14500√κ)`, since `ap = κ^{-1/2}`) implies

* the budget `r·C_E ≤ θ·a·τ₀` of (8), with `θ = 1/2`, `a = ap/√2`;
* the quadratic-absorption bound `14500·r ≤ τ₀`;
* the small-tube bound `ℓ·Kₑ'·r ≤ (ℓ-1)·a·τ₀`, i.e. the iterates stay inside
  `S^{(1-1/ℓ)τ₀}`, where Federer's (R3) constant is `ℓ = 1.004`.

These are exactly the three hypotheses `hbudget`, `hrad`, `hsmall` of
`basin_paper`. -/
theorem paper_radius {ap r τ : ℝ} (hap0 : 0 < ap) (hap1 : ap ≤ 1)
    (hτ : 0 < τ) (hr0 : 0 ≤ r) (hrad : 14500 * r ≤ ap * τ) :
    r * CE ell (ap / Real.sqrt 2) ap (1/2)
        ≤ 1 / 2 * (ap / Real.sqrt 2) * τ
      ∧ 14500 * r ≤ τ
      ∧ ell * (Ke2 (ap / Real.sqrt 2) ap (1/2) * r)
          ≤ (ell - 1) * ((ap / Real.sqrt 2) * τ) := by
  have hs2l := lb_le_sqrt_two
  have hs2u := sqrt_two_le_ub
  have hs2pos : (0:ℝ) < Real.sqrt 2 := by linarith
  have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hapt : (0:ℝ) ≤ ap * τ := by positivity
  have hs2apt : ap * τ * 1.41421356 ≤ ap * τ * Real.sqrt 2 :=
    mul_le_mul_of_nonneg_left hs2l hapt
  have hdiv : ap / Real.sqrt 2 = ap * Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff hs2pos.ne' (by norm_num : (2:ℝ) ≠ 0), mul_assoc, hs2sq]
  refine ⟨?_, ?_, ?_⟩
  · -- the budget of (8)
    have hCE := CE_le_of_kappa hap0 hap1
    have h1 : r * CE ell (ap / Real.sqrt 2) ap (1/2) ≤ r * 5085 :=
      mul_le_mul_of_nonneg_left hCE hr0
    have hRHS : 1 / 2 * (ap / Real.sqrt 2) * τ = ap * Real.sqrt 2 * τ / 4 := by
      rw [hdiv]; ring
    rw [hRHS]
    linarith [h1, hrad, hs2apt]
  · -- the quadratic-absorption bound
    nlinarith [hrad, hap1, hτ.le]
  · -- the small-tube bound
    have hKe2 := Ke2_le_of_kappa hap0 hap1
    have h1 : Ke2 (ap / Real.sqrt 2) ap (1/2) * r ≤ 39.60 * r :=
      mul_le_mul_of_nonneg_right hKe2 hr0
    have hRHS : (ell - 1) * ((ap / Real.sqrt 2) * τ)
        = (ell - 1) * (ap * Real.sqrt 2 * τ / 2) := by rw [hdiv]; ring
    rw [hRHS]
    unfold ell
    linarith [h1, hrad, hs2apt]

/-! ## The domain entry of the basin radius

The working tube has width `ω`, and the assembly needs the normal residual to
stay inside half of it: `Kₑ'·r ≤ a'·(ω/2)` (`Basin/Main.lean`).  Since
`Kₑ' ≤ 39.60` and `2·39.60 ≤ 84`, the paper's domain entry `84 r ≤ a'ω`
supplies it. -/

end Basin

end
