import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# the explicit constants

This file defines the constants of the printable basin radius and proves the
elementary facts about them that the assembly of the main theorem consumes.

Everything here is a function of the two scalars

* `a  = √(μ̄η) = √((1-θ)/κ)`  (the momentum parameter), and
* `ap = √(μ/L) = κ^{-1/2}`,

together with the slack `θ` and the (R3) Lipschitz constant `el` in force on the
tube the iterates actually occupy.  No geometry and no objective appear.

## The paper's chain (Appendix "The constants")

With `a' = κ^{-1/2}`, `a = a'/√2` and `c_g = √(12/5)`:

```
λ  = (1+a)²/(2(1-a))          β  = √(2 + 1/λ)
Kₑ = (c_g + β a')/(1-a)         K_v = β + Kₑ/√2        M = 1 + √2 K_v + K_v²/2
K_g = √(2M)                   K_w = K_v + K_g        K_h = K_v + 2K_g
Kₑ' = Kₑ + K_h a'             ℓ  = (1 - Kₑ'√2/14500)⁻¹
C_δ = ℓ K_h K_w + √(1-θ)·(ℓ K_h Kₑ' + (ℓ²/2) K_h² a')
C_E = √2 C_δ + 2ℓ√λ K_h K_w + (C_δ²/2 + ℓ²λK_h²K_w²)/14500
```

`Ke`, `Kv`, `Kg`, `Kw`, `Kh`, `Ke2`, `Cdelta`, `CElin`, `CEquad`, `CE` below
are *exactly* these (with `Kv a ap θ = β + √(1-θ)·Kₑ`, which is the paper's
`K_v` at the paper's `θ = 1/2`).

## The (R3) constant `el`

`ReachFrame.proj_lip_on` (see `Basin/Geometry.lean`) supplies Federer's
`τ/(τ-r)` on the tube `Sʳ`.  The iterates never leave `S^{bd}` with
`bd = Kₑ'·r/a ≤ √2 Kₑ' τ/14500`, so the constant available there is
`(1 - √2Kₑ'/14500)⁻¹ ≤ 1.004` and *not* the `2` of the tube `S^{τ/2}`.  This is
what keeps the budget constant at `5080.6` for `κ = 1` — the value the paper
tabulates as `5081` — and hence the reach entry of the basin at `τ₀/14500`,
since `2√2·5085 ≤ 14383 ≤ 14500`.

`ell = 1.004` below is the value proved admissible in the paper's regime
(`κ ≥ 1`, `θ = 1/2`) in `Basin/Numeric.lean`; the assembly is stated for an
arbitrary `el` carrying the two hypotheses `1 ≤ el` and
`el·(Kₑ'·r) ≤ (el-1)·a·τ`.
-/

noncomputable section

namespace Basin

open Real

/-- `c_g = √(12/5)`: the quadratic-growth constant of the paper's Lemma
(`dist(x,S) ≤ c_g√((f(x)-f⋆)/μ)`, from `f - f⋆ ≥ (5μ/12)·dist²`). -/
def cg : ℝ := Real.sqrt (12 / 5)

/-- `λ = (1+a)²/(2(1-a))`, the tangential weight of the Lyapunov function. -/
def lam (a : ℝ) : ℝ := (1 + a) ^ 2 / (2 * (1 - a))

/-- `β = √(2 + 1/λ)`, the coercivity constant of the velocity bound. -/
def beta (a : ℝ) : ℝ := Real.sqrt (2 + 1 / lam a)

/-- `Kₑ = (c_g + β·ap)/(1-a)`: the normal-error coercivity constant. -/
def Ke (a ap : ℝ) : ℝ := (cg + beta a * ap) / (1 - a)

/-- `K_v = β + √(1-θ)·Kₑ`: the velocity coercivity constant.  At the paper's
`θ = 1/2` this is `β + Kₑ/√2`. -/
def Kv (a ap θ : ℝ) : ℝ := beta a + Real.sqrt (1 - θ) * Ke a ap

/-- `K_g = √(2M)` with `M = 1 + √2 K_v + K_v²/2`: the gradient bound constant. -/
def Kg (a ap θ : ℝ) : ℝ :=
  Real.sqrt (2 + 2 * Real.sqrt 2 * Kv a ap θ + (Kv a ap θ) ^ 2)

/-- `K_w = K_v + K_g`: bounds `‖v_{n+1}‖`. -/
def Kw (a ap θ : ℝ) : ℝ := Kv a ap θ + Kg a ap θ

/-- `K_h = K_v + 2K_g`: bounds the one-step displacement `‖h_n‖`. -/
def Kh (a ap θ : ℝ) : ℝ := Kv a ap θ + 2 * Kg a ap θ

/-- `Kₑ' = Kₑ + K_h·a'`: bounds `‖e_{n+1}‖√(μ/L)`, the normal error *after* the
step. -/
def Ke2 (a ap θ : ℝ) : ℝ := Ke a ap + Kh a ap θ * ap

/-- `ℓ = 1.004`: the (R3) constant available on the small tube the iterates
occupy, in the paper's regime `κ ≥ 1`, `θ = 1/2`.  See the file header. -/
def ell : ℝ := 1.004

/-- `C_δ = ℓK_hK_w + √(1-θ)·(ℓK_hKₑ' + (ℓ²/2)K_h²a')`: the paper's coefficient
of the `δ_n` bound.  The factor `√(1-θ) = a/a'` is the paper's `1/√2` at
`θ = 1/2`; it is exactly the ratio between the damped momentum `a = √(μ̄/L)` and
the undamped `a' = √(μ/L)` in which Lemma 5 measures `‖e_{n+1}‖`. -/
def Cdelta (el a ap θ : ℝ) : ℝ :=
  el * Kh a ap θ * Kw a ap θ
    + Real.sqrt (1 - θ)
      * (el * Kh a ap θ * Ke2 a ap θ + el ^ 2 / 2 * (Kh a ap θ) ^ 2 * ap)

/-- `C_E^lin = √2C_δ + 2ℓ√λK_hK_w`: the coefficient of the `O(s³)` part of the
one-step error. -/
def CElin (el a ap θ : ℝ) : ℝ :=
  Real.sqrt 2 * Cdelta el a ap θ
    + 2 * el * Real.sqrt (lam a) * Kh a ap θ * Kw a ap θ

/-- `Q = C_δ²/2 + ℓ²λK_h²K_w²`: the coefficient of the `O(s⁴)` part. -/
def CEquad (el a ap θ : ℝ) : ℝ :=
  (Cdelta el a ap θ) ^ 2 / 2
    + el ^ 2 * lam a * (Kh a ap θ) ^ 2 * (Kw a ap θ) ^ 2

/-- `C_E = C_E^lin + Q/14500`: the paper's budget constant.  The `14500` is the
fixed denominator of the reach entry of the basin radius; there is no
circularity, since `C_E` is computed *from* it. -/
def CE (el a ap θ : ℝ) : ℝ := CElin el a ap θ + CEquad el a ap θ / 14500

/-- `C_E` in the paper's printed form. -/
theorem CE_eq (el a ap θ : ℝ) :
    CE el a ap θ
      = Real.sqrt 2 * Cdelta el a ap θ
        + 2 * el * Real.sqrt (lam a) * Kh a ap θ * Kw a ap θ
        + ((Cdelta el a ap θ) ^ 2 / 2
            + el ^ 2 * lam a * (Kh a ap θ) ^ 2 * (Kw a ap θ) ^ 2) / 14500 := by
  simp only [CE, CElin, CEquad]

/-! ## Basic positivity -/

lemma cg_pos : 0 < cg := Real.sqrt_pos.mpr (by norm_num)

lemma cg_nonneg : 0 ≤ cg := Real.sqrt_nonneg _

lemma ell_pos : (0:ℝ) < ell := by unfold ell; norm_num

lemma one_le_ell : (1:ℝ) ≤ ell := by unfold ell; norm_num

lemma lam_pos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : 0 < lam a := by
  unfold lam
  have h1 : (0:ℝ) < 2 * (1 - a) := by linarith
  have h2 : (0:ℝ) < (1 + a) ^ 2 := by positivity
  exact div_pos h2 h1

lemma beta_pos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : 0 < beta a := by
  unfold beta
  apply Real.sqrt_pos.mpr
  have := lam_pos ha0 ha1
  positivity

lemma beta_nonneg (a : ℝ) : 0 ≤ beta a := Real.sqrt_nonneg _

/-- `Kₑ ≥ c_g`: the normal-error constant never beats the quadratic-growth
floor. -/
lemma cg_le_Ke {a ap : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hap : 0 ≤ ap) :
    cg ≤ Ke a ap := by
  unfold Ke
  rw [le_div_iff₀ (by linarith : (0:ℝ) < 1 - a)]
  have hb : 0 ≤ beta a * ap := mul_nonneg (beta_nonneg a) hap
  nlinarith [cg_nonneg]

lemma Ke_pos {a ap : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hap : 0 ≤ ap) :
    0 < Ke a ap :=
  lt_of_lt_of_le cg_pos (cg_le_Ke ha0 ha1 hap)

lemma Kv_pos {a ap θ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hap : 0 ≤ ap)
    (_hθ : θ ≤ 1) : 0 < Kv a ap θ := by
  unfold Kv
  have h1 := beta_pos ha0 ha1
  have h2 : 0 ≤ Real.sqrt (1 - θ) * Ke a ap :=
    mul_nonneg (Real.sqrt_nonneg _) (Ke_pos ha0 ha1 hap).le
  linarith

lemma Kg_pos {a ap θ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hap : 0 ≤ ap)
    (hθ : θ ≤ 1) : 0 < Kg a ap θ := by
  unfold Kg
  apply Real.sqrt_pos.mpr
  have := Kv_pos ha0 ha1 hap hθ
  positivity

lemma Kw_pos {a ap θ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hap : 0 ≤ ap)
    (hθ : θ ≤ 1) : 0 < Kw a ap θ :=
  add_pos (Kv_pos ha0 ha1 hap hθ) (Kg_pos ha0 ha1 hap hθ)

lemma Kh_pos {a ap θ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hap : 0 ≤ ap)
    (hθ : θ ≤ 1) : 0 < Kh a ap θ := by
  unfold Kh
  have h1 := Kv_pos ha0 ha1 hap hθ
  have h2 := Kg_pos ha0 ha1 hap hθ
  linarith

lemma Ke2_pos {a ap θ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hap : 0 ≤ ap)
    (hθ : θ ≤ 1) : 0 < Ke2 a ap θ := by
  unfold Ke2
  have h1 := Ke_pos ha0 ha1 hap
  have h2 : 0 ≤ Kh a ap θ * ap := mul_nonneg (Kh_pos ha0 ha1 hap hθ).le hap
  linarith

/-! ## The perfect square in `K_g`

The radicand of `K_g` is `(√2 + K_v)²`, so the whole chain collapses to `K_v`.
This is used both by the numeric bounds and by the structural comparisons
below. -/

/-- `K_g = √2 + K_v`. -/
theorem Kg_eq {a ap θ : ℝ} (h : 0 ≤ Kv a ap θ) :
    Kg a ap θ = Real.sqrt 2 + Kv a ap θ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : 2 + 2 * Real.sqrt 2 * Kv a ap θ + (Kv a ap θ) ^ 2
      = (Real.sqrt 2 + Kv a ap θ) ^ 2 := by linear_combination -hs
  unfold Kg
  rw [hsq, Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg 2) h)]

/-- `K_w = 2K_v + √2`. -/
theorem Kw_eq {a ap θ : ℝ} (h : 0 ≤ Kv a ap θ) :
    Kw a ap θ = 2 * Kv a ap θ + Real.sqrt 2 := by
  unfold Kw; rw [Kg_eq h]; ring

/-- `K_h = 3K_v + 2√2`. -/
theorem Kh_eq {a ap θ : ℝ} (h : 0 ≤ Kv a ap θ) :
    Kh a ap θ = 3 * Kv a ap θ + 2 * Real.sqrt 2 := by
  unfold Kh; rw [Kg_eq h]; ring

/-! ## Positivity of the budget constants -/

lemma Cdelta_pos {el a ap θ : ℝ} (hel : 1 ≤ el) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hap : 0 ≤ ap) (hθ : θ ≤ 1) : 0 < Cdelta el a ap θ := by
  unfold Cdelta
  have h1 := Kh_pos ha0 ha1 hap hθ
  have h2 := Kw_pos ha0 ha1 hap hθ
  have h3 := Ke2_pos ha0 ha1 hap hθ
  have h4 : (0:ℝ) < el := by linarith
  have hA : 0 < el * Kh a ap θ * Kw a ap θ := by positivity
  have hB : 0 ≤ Real.sqrt (1 - θ)
      * (el * Kh a ap θ * Ke2 a ap θ + el ^ 2 / 2 * (Kh a ap θ) ^ 2 * ap) := by
    have := Real.sqrt_nonneg (1 - θ)
    positivity
  linarith

lemma CElin_pos {el a ap θ : ℝ} (hel : 1 ≤ el) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hap : 0 ≤ ap) (hθ : θ ≤ 1) : 0 < CElin el a ap θ := by
  unfold CElin
  have h1 := Cdelta_pos hel ha0 ha1 hap hθ
  have h2 := Kh_pos ha0 ha1 hap hθ
  have h3 := Kw_pos ha0 ha1 hap hθ
  have h4 : 0 < Real.sqrt (lam a) := Real.sqrt_pos.mpr (lam_pos ha0 ha1)
  have h5 : (0:ℝ) < el := by linarith
  have hA : 0 < Real.sqrt 2 * Cdelta el a ap θ := by positivity
  have hB : 0 < 2 * el * Real.sqrt (lam a) * Kh a ap θ * Kw a ap θ := by
    positivity
  linarith

lemma CEquad_nonneg {el a ap θ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    0 ≤ CEquad el a ap θ := by
  unfold CEquad
  have hlam := (lam_pos ha0 ha1).le
  have h1 : (0:ℝ) ≤ (Cdelta el a ap θ) ^ 2 / 2 := by positivity
  have h2 : (0:ℝ) ≤ el ^ 2 * lam a * (Kh a ap θ) ^ 2 * (Kw a ap θ) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hlam) (sq_nonneg _))
      (sq_nonneg _)
  linarith

lemma CE_pos {el a ap θ : ℝ} (hel : 1 ≤ el) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hap : 0 ≤ ap) (hθ : θ ≤ 1) : 0 < CE el a ap θ := by
  unfold CE
  have h1 := CElin_pos hel ha0 ha1 hap hθ
  have h2 := CEquad_nonneg (el := el) (ap := ap) (θ := θ) ha0 ha1
  have : (0:ℝ) ≤ CEquad el a ap θ / 14500 := by positivity
  linarith

end Basin

end
