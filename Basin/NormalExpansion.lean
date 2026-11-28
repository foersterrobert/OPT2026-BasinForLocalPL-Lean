import Basin.Geometry
import Basin.Constants
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lemma 3 of the paper (normal expansion)

The paper's Lemma 3 reads:

> Let `p ∈ S`, `u ⟂ T_p S`, `x = p + u` with `[p,x] ⊆ U`, and put
> `Q(s) := ⟪∇²f(p+su)u, u⟫`.  Then
> `f(x) - f⋆ = ∫₀¹ (1-s) Q(s) ds` and
> `⟪∇f(x), u⟫ - (f(x)-f⋆) = ∫₀¹ s Q(s) ds`.
> If moreover `L_H‖u‖ ≤ μ/2`, then
> *(i)* `f(x) - f⋆ ≥ (5μ/12)‖u‖²` and
> *(ii)* `⟪∇f(x), u⟫ ≥ f(x) - f⋆ + (μ̄/2)‖u‖²`.

**Both identities are proved here**, not assumed: `normal_expansion_identities`
derives them from the fundamental theorem of calculus and integration by parts
applied to `g(t) := f(p+tu)`, exactly as the appendix does.  The only calculus
input taken as a hypothesis is what `Q` *is*: that `t ↦ ⟪∇f(p+tu), u⟫` is
differentiable with derivative `Q(s)` at `s`.  That is the definition of the
second directional derivative; no Hessian object is needed, and none is
introduced.  (`Mathlib`'s `gradient` supplies the first derivative: the chain
rule step `g'(t) = ⟪∇f(p+tu), u⟫` is *proved* from differentiability of `f`
along the segment, in `hasDerivAt_restrict`.)

Parts (i) and (ii) are then proved from the two integral identities together
with the paper's own two inputs:

* `hQ0 : μ‖u‖² ≤ Q 0`   — this is (P2), the normal Hessian bound,
  (P2).  It is a hypothesis *of this file only*: the caller
  discharges it with `Basin.normalhess_of_pl`, which derives it from (A2)–(A4)
  through Rebjock–Boumal's Corollary 2.17 (`Basin/MorseBottBridge.lean`).
* `hQlip : |Q s - Q 0| ≤ L_H‖u‖³ s`  — this is (A4), the `L_H`-Lipschitz
  Hessian, contracted along the segment.

## The arithmetic, checked against the paper

From the two inputs, `Q(s) ≥ (μ - L_H s‖u‖)‖u‖²` on `[0,1]`, so

* `∫₀¹(1-s)Q ≥ (μ/2 - L_H‖u‖/6)‖u‖² ≥ (μ/2 - μ/12)‖u‖² = (5μ/12)‖u‖²`,
* `∫₀¹ sQ    ≥ (μ/2 - L_H‖u‖/3)‖u‖² ≥ (μ/2 - μ/6)‖u‖²  = (μ/3)‖u‖²`,

both under `L_H‖u‖ ≤ μ/2`.  This agrees with the appendix verbatim.  Note that
part (ii) of the *statement* asks only for `μ̄/2 = μ/4`, while the *proof*
delivers `μ/3`; we prove the sharp `μ/3` (`normal_expansion_aiming`) and
deduce the stated `μ̄/2` form (`normal_expansion_aiming_mubar`) from it.

## Relation to the assembly

`Basin.basin_paper` currently takes quadratic growth and strong aiming as
hypotheses `hQG`, `haim` on the whole tube.  This file is what produces them
from (A2)+(A4) on the ball `{L_H·dist(·,S) ≤ μ/2}`.  Two remarks on the fit:

* `hQG` is stated with the constant `5μ/12`, which is exactly what Lemma 3 (growth bound)
  gives.  This is the constant the assembly is built on: the coercivity chain
  reads it through `c_g = √(12/5)` rather than `√2` in `Kₑ` (`Basin.cg` in
  `Constants.lean`).  No rescaling of `μ` is involved anywhere.
* `haim` is stated with `μ̄/2`; Lemma 3 (aiming bound) gives it (indeed `μ/3 ≥ μ̄/2`
  whenever `μ̄ ≤ 2μ/3`, in particular for the paper's `μ̄ = μ/2`).

The last section (`growth_on_halfTube`, `aiming_on_halfTube`) puts (i) and (ii)
in exactly the `∀ y ∈ halfTube S ω, …` shape those two hypotheses have, using
`ReachFrame.proj_dist` to identify `‖u‖` with `dist(y, S)`.
-/

noncomputable section

open Set MeasureTheory intervalIntegral

namespace Basin

variable {d : ℕ}

/-! ## Elementary integrability helpers -/

private theorem uIcc01 : uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := uIcc_of_le (by norm_num)

private theorem intIntegrable_of_contOn {φ : ℝ → ℝ} (h : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    IntervalIntegrable φ volume 0 1 :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc01])

private theorem contOn_of_hasDerivAt {φ φ' : ℝ → ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s) : ContinuousOn φ (Icc (0 : ℝ) 1) :=
  fun s hs => (h s hs).continuousAt.continuousWithinAt

/-! ## The two identities, in one variable

`g(0) = f⋆`, `g'(0) = 0`, `g'' = Q` give both identities of Lemma 3 by the
fundamental theorem of calculus and one integration by parts. -/

section OneDim

variable {g g' Q : ℝ → ℝ}

/-- `∫₀¹ (1-s)·g''(s) ds = g(1) - g(0)` when `g'(0) = 0`.  This is the first
identity of Lemma 3. -/
theorem integral_one_sub_mul_second_deriv
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g' (Q s) s)
    (hQ : ContinuousOn Q (Icc (0 : ℝ) 1)) (hg'0 : g' 0 = 0) :
    ∫ s in (0 : ℝ)..1, (1 - s) * Q s = g 1 - g 0 := by
  have hQint : IntervalIntegrable Q volume 0 1 := intIntegrable_of_contOn hQ
  have hg'int : IntervalIntegrable g' volume 0 1 :=
    intIntegrable_of_contOn (contOn_of_hasDerivAt hg')
  have hFTC : ∫ s in (0 : ℝ)..1, g' s = g 1 - g 0 :=
    integral_eq_sub_of_hasDerivAt (fun s hs => hg s (by rwa [uIcc01] at hs)) hg'int
  have hIBP :
      ∫ s in (0 : ℝ)..1, (1 - s) * Q s
        = (1 - 1) * g' 1 - (1 - 0) * g' 0 - ∫ s in (0 : ℝ)..1, (-1 : ℝ) * g' s :=
    integral_mul_deriv_eq_deriv_mul
      (u := fun s : ℝ => 1 - s) (u' := fun _ : ℝ => (-1 : ℝ)) (v := g') (v' := Q)
      (fun s _ => by simpa using (hasDerivAt_id s).const_sub 1)
      (fun s hs => hg' s (by rwa [uIcc01] at hs))
      (intervalIntegrable_const) hQint
  have hneg : ∫ s in (0 : ℝ)..1, (-1 : ℝ) * g' s = -(g 1 - g 0) := by
    simp_rw [neg_one_mul]
    rw [intervalIntegral.integral_neg, hFTC]
  rw [hIBP, hneg, hg'0]
  ring

/-- `∫₀¹ s·g''(s) ds = g'(1) - (g(1) - g(0))`.  This is the second identity of
Lemma 3 (no hypothesis on `g'(0)` is needed for it). -/
theorem integral_mul_second_deriv
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g' (Q s) s)
    (hQ : ContinuousOn Q (Icc (0 : ℝ) 1)) :
    ∫ s in (0 : ℝ)..1, s * Q s = g' 1 - (g 1 - g 0) := by
  have hQint : IntervalIntegrable Q volume 0 1 := intIntegrable_of_contOn hQ
  have hg'int : IntervalIntegrable g' volume 0 1 :=
    intIntegrable_of_contOn (contOn_of_hasDerivAt hg')
  have hFTC : ∫ s in (0 : ℝ)..1, g' s = g 1 - g 0 :=
    integral_eq_sub_of_hasDerivAt (fun s hs => hg s (by rwa [uIcc01] at hs)) hg'int
  have hIBP :
      ∫ s in (0 : ℝ)..1, s * Q s
        = 1 * g' 1 - 0 * g' 0 - ∫ s in (0 : ℝ)..1, (1 : ℝ) * g' s :=
    integral_mul_deriv_eq_deriv_mul
      (u := fun s : ℝ => s) (u' := fun _ : ℝ => (1 : ℝ)) (v := g') (v' := Q)
      (fun s _ => hasDerivAt_id s)
      (fun s hs => hg' s (by rwa [uIcc01] at hs))
      (intervalIntegrable_const) hQint
  have hone : ∫ s in (0 : ℝ)..1, (1 : ℝ) * g' s = g 1 - g 0 := by
    simp_rw [one_mul]; exact hFTC
  rw [hIBP, hone]
  ring

end OneDim

/-! ## The two integral estimates -/

/-- `∫₀¹ (c₀ + c₁s + c₂s²) ds = c₀ + c₁/2 + c₂/3`. -/
private theorem integral_quadratic (c0 c1 c2 : ℝ) :
    ∫ s in (0 : ℝ)..1, (c0 + c1 * s + c2 * s ^ 2) = c0 + c1 / 2 + c2 / 3 := by
  have hd : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ => c0 * t + c1 * t ^ 2 / 2 + c2 * t ^ 3 / 3)
        (c0 + c1 * s + c2 * s ^ 2) s := by
    intro s
    have e1 : HasDerivAt (fun t : ℝ => t) 1 s := hasDerivAt_id s
    have e2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have e3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * s ^ 2) s := by
      simpa using hasDerivAt_pow 3 s
    have h := ((e1.const_mul c0).add ((e2.const_mul c1).div_const 2)).add
      ((e3.const_mul c2).div_const 3)
    convert h using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ => c0 + c1 * s + c2 * s ^ 2) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have := integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => c0 * t + c1 * t ^ 2 / 2 + c2 * t ^ 3 / 3)
    (f' := fun s : ℝ => c0 + c1 * s + c2 * s ^ 2) (a := 0) (b := 1)
    (fun s _ => hd s) hint
  rw [this]
  norm_num

/-- The lower bound `Q(s) ≥ (μ - L_H s‖u‖)‖u‖²` integrated against `(1-s)`:
`∫₀¹ (1-s)Q ≥ (μ/2 - L_H‖u‖/6)‖u‖²`. -/
theorem integral_one_sub_lower {Q : ℝ → ℝ} {mu LH nu : ℝ}
    (hQ : ContinuousOn Q (Icc (0 : ℝ) 1))
    (hlb : ∀ s ∈ Icc (0 : ℝ) 1, (mu - LH * s * nu) * nu ^ 2 ≤ Q s) :
    (mu / 2 - LH * nu / 6) * nu ^ 2 ≤ ∫ s in (0 : ℝ)..1, (1 - s) * Q s := by
  have hcalc :
      ∫ s in (0 : ℝ)..1, (1 - s) * ((mu - LH * s * nu) * nu ^ 2)
        = (mu / 2 - LH * nu / 6) * nu ^ 2 := by
    have hrw : (fun s : ℝ => (1 - s) * ((mu - LH * s * nu) * nu ^ 2))
        = fun s : ℝ =>
            mu * nu ^ 2 + (-(mu * nu ^ 2) - LH * nu ^ 3) * s + (LH * nu ^ 3) * s ^ 2 := by
      funext s; ring
    rw [hrw, integral_quadratic]
    ring
  rw [← hcalc]
  refine integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_ ?_
  · exact intIntegrable_of_contOn (((continuous_const.sub continuous_id).continuousOn).mul hQ)
  · intro s hs
    have h1 : (0 : ℝ) ≤ 1 - s := by simpa using hs.2
    exact mul_le_mul_of_nonneg_left (hlb s hs) h1

/-- The same lower bound integrated against `s`: `∫₀¹ sQ ≥ (μ/2 - L_H‖u‖/3)‖u‖²`. -/
theorem integral_mul_lower {Q : ℝ → ℝ} {mu LH nu : ℝ}
    (hQ : ContinuousOn Q (Icc (0 : ℝ) 1))
    (hlb : ∀ s ∈ Icc (0 : ℝ) 1, (mu - LH * s * nu) * nu ^ 2 ≤ Q s) :
    (mu / 2 - LH * nu / 3) * nu ^ 2 ≤ ∫ s in (0 : ℝ)..1, s * Q s := by
  have hcalc :
      ∫ s in (0 : ℝ)..1, s * ((mu - LH * s * nu) * nu ^ 2)
        = (mu / 2 - LH * nu / 3) * nu ^ 2 := by
    have hrw : (fun s : ℝ => s * ((mu - LH * s * nu) * nu ^ 2))
        = fun s : ℝ => 0 + (mu * nu ^ 2) * s + (-(LH * nu ^ 3)) * s ^ 2 := by
      funext s; ring
    rw [hrw, integral_quadratic]
    ring
  rw [← hcalc]
  refine integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_ ?_
  · exact intIntegrable_of_contOn (continuous_id.continuousOn.mul hQ)
  · intro s hs
    exact mul_le_mul_of_nonneg_left (hlb s hs) hs.1

/-! ## The chain rule along the segment `[p, p+u]` -/

/-- `t ↦ f(p + tu)` has derivative `⟪∇f(p+tu), u⟫`.  This is the chain rule; it
needs only differentiability of `f` at the point. -/
theorem hasDerivAt_restrict {f : E d → ℝ} {p u : E d} {s : ℝ}
    (hd : DifferentiableAt ℝ f (p + s • u)) :
    HasDerivAt (fun t : ℝ => f (p + t • u)) (@inner ℝ _ _ (gradient f (p + s • u)) u) s := by
  have hγ : HasDerivAt (fun t : ℝ => p + t • u) u s := by
    simpa using ((hasDerivAt_id s).smul_const u).const_add p
  have h := hd.hasFDerivAt.comp_hasDerivAt s hγ
  rwa [inner_gradient_left]

/-! ## Lemma 3 -/

section Lemma5

variable {f : E d → ℝ} {p u : E d} {Q : ℝ → ℝ}

/-- **Lemma 3, the two identities.**  With `Q(s)` the second derivative of
`t ↦ f(p+tu)` at `s`, `g(0) = f(p)` and `∇f(p) = 0`:

* `f(p+u) - f(p) = ∫₀¹ (1-s) Q(s) ds`,
* `⟪∇f(p+u), u⟫ - (f(p+u) - f(p)) = ∫₀¹ s Q(s) ds`.

`hdiff` says `f` is differentiable along the segment `[p, p+u]` — the paper's
`[p,x] ⊆ U` — and `hQ` says exactly that `Q` is the second directional
derivative, i.e. `Q(s) = ⟪∇²f(p+su)u, u⟫`. -/
theorem normal_expansion_identities
    (hdiff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (p + s • u))
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => @inner ℝ _ _ (gradient f (p + t • u)) u) (Q s) s)
    (hQcont : ContinuousOn Q (Icc (0 : ℝ) 1)) (hgrad0 : gradient f p = 0) :
    f (p + u) - f p = ∫ s in (0 : ℝ)..1, (1 - s) * Q s ∧
      @inner ℝ _ _ (gradient f (p + u)) u - (f (p + u) - f p)
        = ∫ s in (0 : ℝ)..1, s * Q s := by
  set g : ℝ → ℝ := fun t : ℝ => f (p + t • u) with hgdef
  set g' : ℝ → ℝ := fun t : ℝ => @inner ℝ _ _ (gradient f (p + t • u)) u with hg'def
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs =>
    hasDerivAt_restrict (hdiff s hs)
  have hg1 : g 1 = f (p + u) := by simp [hgdef]
  have hg0 : g 0 = f p := by simp [hgdef]
  have hg'1 : g' 1 = @inner ℝ _ _ (gradient f (p + u)) u := by simp [hg'def]
  have hg'0 : g' 0 = 0 := by
    simp only [hg'def, zero_smul, add_zero, hgrad0, inner_zero_left]
  constructor
  · rw [← hg1, ← hg0]
    exact (integral_one_sub_mul_second_deriv hg hQ hQcont hg'0).symm
  · rw [← hg1, ← hg0, ← hg'1]
    exact (integral_mul_second_deriv hg hQ hQcont).symm

/-- The pointwise lower bound `Q(s) ≥ (μ - L_H s‖u‖)‖u‖²` of the appendix, from
(P2) at `s = 0` and the `L_H`-Lipschitz Hessian (A4). -/
theorem Q_lower_bound {mu LH : ℝ}
    (hQ0 : mu * ‖u‖ ^ 2 ≤ Q 0)
    (hQlip : ∀ s ∈ Icc (0 : ℝ) 1, |Q s - Q 0| ≤ LH * ‖u‖ ^ 3 * s) :
    ∀ s ∈ Icc (0 : ℝ) 1, (mu - LH * s * ‖u‖) * ‖u‖ ^ 2 ≤ Q s := by
  intro s hs
  have h := (abs_le.mp (hQlip s hs)).1
  nlinarith [hQ0, h]

/-- **Lemma 3 (growth bound): quadratic growth.**  `f(x) - f⋆ ≥ (5μ/12)‖u‖²` on the ball
`L_H‖u‖ ≤ μ/2`. -/
theorem normal_expansion_growth {mu LH : ℝ}
    (hdiff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (p + s • u))
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => @inner ℝ _ _ (gradient f (p + t • u)) u) (Q s) s)
    (hQcont : ContinuousOn Q (Icc (0 : ℝ) 1)) (hgrad0 : gradient f p = 0)
    (hfp : f p = fStar f)
    (hQ0 : mu * ‖u‖ ^ 2 ≤ Q 0)
    (hQlip : ∀ s ∈ Icc (0 : ℝ) 1, |Q s - Q 0| ≤ LH * ‖u‖ ^ 3 * s)
    (hball : LH * ‖u‖ ≤ mu / 2) :
    5 * mu / 12 * ‖u‖ ^ 2 ≤ f (p + u) - fStar f := by
  have hid := (normal_expansion_identities hdiff hQ hQcont hgrad0).1
  have hlow := integral_one_sub_lower (mu := mu) (LH := LH) (nu := ‖u‖) hQcont
    (Q_lower_bound hQ0 hQlip)
  rw [hfp] at hid
  rw [hid]
  refine le_trans ?_ hlow
  have hu2 : (0 : ℝ) ≤ ‖u‖ ^ 2 := sq_nonneg _
  nlinarith [hball, hu2]

/-- **Lemma 3 (aiming bound): strong aiming, sharp form.**  `⟪∇f(x),u⟫ ≥ f(x)-f⋆ + (μ/3)‖u‖²`
on the ball `L_H‖u‖ ≤ μ/2`.  This is what the appendix's proof delivers. -/
theorem normal_expansion_aiming {mu LH : ℝ}
    (hdiff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (p + s • u))
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => @inner ℝ _ _ (gradient f (p + t • u)) u) (Q s) s)
    (hQcont : ContinuousOn Q (Icc (0 : ℝ) 1)) (hgrad0 : gradient f p = 0)
    (hfp : f p = fStar f)
    (hQ0 : mu * ‖u‖ ^ 2 ≤ Q 0)
    (hQlip : ∀ s ∈ Icc (0 : ℝ) 1, |Q s - Q 0| ≤ LH * ‖u‖ ^ 3 * s)
    (hball : LH * ‖u‖ ≤ mu / 2) :
    f (p + u) - fStar f + mu / 3 * ‖u‖ ^ 2 ≤ @inner ℝ _ _ (gradient f (p + u)) u := by
  have hid := (normal_expansion_identities hdiff hQ hQcont hgrad0).2
  have hlow := integral_mul_lower (mu := mu) (LH := LH) (nu := ‖u‖) hQcont
    (Q_lower_bound hQ0 hQlip)
  rw [hfp] at hid
  have hu2 : (0 : ℝ) ≤ ‖u‖ ^ 2 := sq_nonneg _
  have hstep : mu / 3 * ‖u‖ ^ 2 ≤ (mu / 2 - LH * ‖u‖ / 3) * ‖u‖ ^ 2 := by
    nlinarith [hball, hu2]
  linarith [hid.symm.le, hid.le, hlow, hstep]

/-- **Lemma 3 (aiming bound), the statement's form.**  With the retuned modulus
`μ̄ = μ/2`, `⟪∇f(x),u⟫ ≥ f(x)-f⋆ + (μ̄/2)‖u‖²`.  (Any `μ̄ ≤ 2μ/3` works.) -/
theorem normal_expansion_aiming_mubar {mu LH mubar : ℝ}
    (hdiff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (p + s • u))
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => @inner ℝ _ _ (gradient f (p + t • u)) u) (Q s) s)
    (hQcont : ContinuousOn Q (Icc (0 : ℝ) 1)) (hgrad0 : gradient f p = 0)
    (hfp : f p = fStar f)
    (hQ0 : mu * ‖u‖ ^ 2 ≤ Q 0)
    (hQlip : ∀ s ∈ Icc (0 : ℝ) 1, |Q s - Q 0| ≤ LH * ‖u‖ ^ 3 * s)
    (hball : LH * ‖u‖ ≤ mu / 2) (hmubar : mubar ≤ 2 * mu / 3) :
    f (p + u) - fStar f + mubar / 2 * ‖u‖ ^ 2
      ≤ @inner ℝ _ _ (gradient f (p + u)) u := by
  have h := normal_expansion_aiming hdiff hQ hQcont hgrad0 hfp hQ0 hQlip hball
  have hu2 : (0 : ℝ) ≤ ‖u‖ ^ 2 := sq_nonneg _
  nlinarith [h, hu2, hmubar]

end Lemma5

/-! ## The tube-level form: `hQG` and `haim` of `basin_paper`

At a tube point `y`, take `p = π(y)` and `u = e(y) = y - π(y)`; then `y = p+u`
and `‖u‖ = dist(y,S)`.  The hypotheses below are Lemma 3's, quantified over the
tube: `f` vanishes to first order on `S` (`hfp`, `hgrad0` — `S` is the set of
minimizers), the second directional derivative along the normal segment exists
(`hQ`, `hQcont`), it is `≥ μ‖u‖²` at the base point (`hQ0`, i.e. (P2))
and moves by at most `L_H‖u‖³s` (`hQlip`, i.e. (A4)).  `hball` is the curvature
budget `L_H·dist(y,S) ≤ μ/2`, which the paper's `μ/(84 L_H)` entry radius buys. -/

section Tube

variable {S : Set (E d)} {τ ω : ℝ}

/-- **Lemma 3 (growth bound) on the tube.**  Quadratic growth with the constant `5μ/12`
that Lemma 3 delivers (the paper's `q = √(12/5)` is its reciprocal square
root form). -/
theorem growth_on_halfTube (G : ReachFrame S τ ω) {f : E d → ℝ} {mu LH : ℝ}
    {Q : E d → ℝ → ℝ}
    (hfp : ∀ y ∈ halfTube S ω, f (G.proj y) = fStar f)
    (hgrad0 : ∀ y ∈ halfTube S ω, gradient f (G.proj y) = 0)
    (hdiff : ∀ y ∈ halfTube S ω, ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ f (G.proj y + s • G.nres y))
    (hQ : ∀ y ∈ halfTube S ω, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ =>
        @inner ℝ _ _ (gradient f (G.proj y + t • G.nres y)) (G.nres y)) (Q y s) s)
    (hQcont : ∀ y ∈ halfTube S ω, ContinuousOn (Q y) (Icc (0 : ℝ) 1))
    (hQ0 : ∀ y ∈ halfTube S ω, mu * ‖G.nres y‖ ^ 2 ≤ Q y 0)
    (hQlip : ∀ y ∈ halfTube S ω, ∀ s ∈ Icc (0 : ℝ) 1,
      |Q y s - Q y 0| ≤ LH * ‖G.nres y‖ ^ 3 * s)
    (hball : ∀ y ∈ halfTube S ω, LH * Metric.infDist y S ≤ mu / 2) :
    ∀ y ∈ halfTube S ω, 5 * mu / 12 * Metric.infDist y S ^ 2 ≤ f y - fStar f := by
  intro y hy
  have hsum : G.proj y + G.nres y = y := by
    simp [ReachFrame.nres]
  have hnorm : ‖G.nres y‖ = Metric.infDist y S := G.proj_dist y hy
  have h := normal_expansion_growth (f := f) (p := G.proj y) (u := G.nres y)
    (Q := Q y) (mu := mu) (LH := LH)
    (hdiff y hy) (hQ y hy) (hQcont y hy) (hgrad0 y hy) (hfp y hy)
    (hQ0 y hy) (hQlip y hy) (by rw [hnorm]; exact hball y hy)
  rwa [hsum, hnorm] at h

/-- **Lemma 3 (aiming bound) on the tube.**  Strong aiming in exactly the shape of
`basin_paper`'s `haim`, for any `μ̄ ≤ 2μ/3` — in particular the paper's
`μ̄ = μ/2`. -/
theorem aiming_on_halfTube (G : ReachFrame S τ ω) {f : E d → ℝ} {mu LH mubar : ℝ}
    {Q : E d → ℝ → ℝ}
    (hfp : ∀ y ∈ halfTube S ω, f (G.proj y) = fStar f)
    (hgrad0 : ∀ y ∈ halfTube S ω, gradient f (G.proj y) = 0)
    (hdiff : ∀ y ∈ halfTube S ω, ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ f (G.proj y + s • G.nres y))
    (hQ : ∀ y ∈ halfTube S ω, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ =>
        @inner ℝ _ _ (gradient f (G.proj y + t • G.nres y)) (G.nres y)) (Q y s) s)
    (hQcont : ∀ y ∈ halfTube S ω, ContinuousOn (Q y) (Icc (0 : ℝ) 1))
    (hQ0 : ∀ y ∈ halfTube S ω, mu * ‖G.nres y‖ ^ 2 ≤ Q y 0)
    (hQlip : ∀ y ∈ halfTube S ω, ∀ s ∈ Icc (0 : ℝ) 1,
      |Q y s - Q y 0| ≤ LH * ‖G.nres y‖ ^ 3 * s)
    (hball : ∀ y ∈ halfTube S ω, LH * Metric.infDist y S ≤ mu / 2)
    (hmubar : mubar ≤ 2 * mu / 3) :
    ∀ y ∈ halfTube S ω,
      @inner ℝ _ _ (gradient f y) (G.nres y)
        ≥ f y - fStar f + mubar / 2 * ‖G.nres y‖ ^ 2 := by
  intro y hy
  have hsum : G.proj y + G.nres y = y := by
    simp [ReachFrame.nres]
  have hnorm : ‖G.nres y‖ = Metric.infDist y S := G.proj_dist y hy
  have h := normal_expansion_aiming_mubar (f := f) (p := G.proj y) (u := G.nres y)
    (Q := Q y) (mu := mu) (LH := LH) (mubar := mubar)
    (hdiff y hy) (hQ y hy) (hQcont y hy) (hgrad0 y hy) (hfp y hy)
    (hQ0 y hy) (hQlip y hy) (by rw [hnorm]; exact hball y hy) hmubar
  rw [hsum] at h
  exact h

end Tube

end Basin

end
