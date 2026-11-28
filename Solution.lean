import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.Thickening
import Basin.FromReach

abbrev PosR := {r : NNReal // 0 < r}
variable (d : ℕ) (μ L : PosR)
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "κ" => ((L : ℝ) / μ)

structure ProblemInstance where
  f : ℝᵈ → ℝ  -- Objective function
  x₀ : ℝᵈ     -- Starting point
  d₀ : PosR   -- Radius of U around 𝓢
  τ₀ : PosR   -- Lower bound on the reach of 𝓢
  L_H : PosR  -- Lipschitz bound for the Hessian on U

variable {d} (P : ProblemInstance d)
local notation "f⋆" => sInf (Set.range P.f)
local notation "𝓢" => Set.ofPred (IsMinOn P.f Set.univ)
local notation "𝓢^[" r "]" => Metric.thickening (r : ℝ) 𝓢
local notation "U" => 𝓢^[P.d₀]
local notation "∇f" => gradient P.f
local notation "∇²f" => fderiv ℝ ∇f
local notation "r⋆" => (1 / Real.sqrt κ) *
  min ((P.d₀ : ℝ) / 42) (min ((μ : ℝ) / (84 * P.L_H)) ((P.τ₀ : ℝ) / 14500))

structure ProblemInstance.Admissible : Prop where
  -- §2: L ≥ μ > 0
  mu_le_L : μ ≤ L
  -- 𝓢 is nonempty
  hasMinimizer : Set.Nonempty 𝓢
  -- f is C² on U
  C2 : ContDiffOn ℝ 2 P.f U
  -- (A1) reach(𝓢) ≥ τ₀
  A1_reach : ∀ x ∈ 𝓢^[P.τ₀], ∃! p, p ∈ 𝓢 ∧ dist x p = Metric.infDist x 𝓢
  -- (A2) f is μ-PL on U
  A2_PL : ∀ x ∈ U, ‖∇f x‖ ^ 2 ≥ 2 * (μ : ℝ) * (P.f x - f⋆)
  -- (A3) ∇f is L-Lipschitz on U
  A3_grad : LipschitzOnWith L ∇f U
  -- (A4) ∇²f is L_H-Lipschitz on U
  A4_hess : LipschitzOnWith P.L_H ∇²f U
  -- (3) dist(x₀, 𝓢) ≤ r⋆
  init_radius : Metric.infDist P.x₀ 𝓢 ≤ r⋆

/-- Equations (1)–(2), started at rest. Return the iterate and extrapolated point. -/
noncomputable def ProblemInstance.nesterov (n : ℕ) : ℝᵈ × ℝᵈ :=
  let η := 1 / (L : ℝ)
  -- «μ̄» is a quoted identifier, so that Lean reads μ with its bar as one name
  let «μ̄» := (μ : ℝ) / 2
  let a := Real.sqrt («μ̄» * η)
  let ρ := (1 - a) / (1 + a)
  let extrapolate (x v : ℝᵈ) := x + Real.sqrt η • v
  let step := fun (xₙ, vₙ) =>
    let x'ₙ := extrapolate xₙ vₙ
    let gₙ := ∇f x'ₙ
    (x'ₙ - η • gₙ, ρ • (vₙ - Real.sqrt η • gₙ))
  let (xₙ, vₙ) := (step^[n]) (P.x₀, 0)
  (xₙ, extrapolate xₙ vₙ)

/-- The pair-valued iteration is the existing position–velocity recursion. -/
private theorem iterate_nesterovStep (f : ℝᵈ → ℝ) (η ρ : ℝ)
    (s₀ : Basin.NesterovState d) (n : ℕ) :
    let step := fun (p : ℝᵈ × ℝᵈ) =>
      let s := Basin.nesterovStep f η ρ ⟨p.1, p.2⟩
      (s.x, s.v)
    let s := Basin.nesterovSeqGen f η ρ s₀ n
    (step^[n]) (s₀.x, s₀.v) = (s.x, s.v) := by
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Basin.nesterovSeqGen_succ]

/-- Main Theorem (Explicit basin). -/
theorem local_acceleration (h : P.Admissible μ L) (n : ℕ) :
    let (xₙ, x'ₙ) := P.nesterov μ L n
    xₙ ∈ U        -- the iterate stays in U
      ∧ x'ₙ ∈ U   -- the gradient is evaluated in U
      ∧ P.f xₙ - f⋆ ≤ 2 * Real.exp (-(n : ℝ) / (3 * Real.sqrt κ)) * (P.f P.x₀ - f⋆) := by
  have hmu : 0 < (μ : ℝ) := NNReal.coe_pos.mpr μ.property
  have hL : 0 < (L : ℝ) := NNReal.coe_pos.mpr L.property
  have hmuL : (μ : ℝ) ≤ (L : ℝ) := NNReal.coe_le_coe.mpr h.mu_le_L
  have hLH : 0 < (P.L_H : ℝ) := NNReal.coe_pos.mpr P.L_H.property
  have hτ : 0 < (P.τ₀ : ℝ) := NNReal.coe_pos.mpr P.τ₀.property
  have hd : 0 < (P.d₀ : ℝ) := NNReal.coe_pos.mpr P.d₀.property
  have hS : 𝓢 = Basin.argminSet P.f := by
    ext x
    simp [isMinOn_iff, Basin.argminSet]
  have htube (r : ℝ) : Basin.openMetricTube 𝓢 r = Metric.thickening r 𝓢 := by
    ext x
    exact (Metric.mem_thickening_iff_infDist_lt h.hasMinimizer).symm
  have hreach : Basin.HasReachAtLeast 𝓢 (P.τ₀ : ℝ) :=
    ⟨hτ, fun x hx => h.A1_reach x ((Metric.mem_thickening_iff_infDist_lt h.hasMinimizer).mpr hx)⟩
  have hopen : IsOpen U := Metric.isOpen_thickening
  have hdiff : DifferentiableOn ℝ P.f U := h.C2.differentiableOn (by norm_num)
  have hHess : ∀ x ∈ U, HasFDerivAt ∇f (∇²f x) x := by
    intro x hx
    have hC1 : ContDiffAt ℝ 1 (fderiv ℝ P.f) x :=
      (h.C2.contDiffAt (hopen.mem_nhds hx)).fderiv_right_succ
    let inverseRiesz :=
      (InnerProductSpace.toDual ℝ ℝᵈ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hgrad := inverseRiesz.differentiableAt.comp x (hC1.differentiableAt one_ne_zero)
    exact hgrad.hasFDerivAt
  have hHlip : ∀ x ∈ U, ∀ z ∈ U, ‖∇²f x - ∇²f z‖ ≤ (P.L_H : ℝ) * ‖x - z‖ := by
    intro x hx z hz
    simpa only [dist_eq_norm] using h.A4_hess.dist_le_mul x hx z hz
  let η := 1 / (L : ℝ)
  let a := Real.sqrt (((μ : ℝ) / 2) * η)
  let ρ := (1 - a) / (1 + a)
  have ha : a = 1 / Real.sqrt (2 * κ) := by
    calc
      a = Real.sqrt (1 / (2 * κ)) := by
        dsimp only [a, η]
        congr 1
        field_simp [hL.ne', hmu.ne']
      _ = 1 / Real.sqrt (2 * κ) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hdist : Metric.infDist P.x₀ 𝓢 ≤
      min ((P.d₀ : ℝ) / 42) (min ((μ : ℝ) / (84 * P.L_H)) ((P.τ₀ : ℝ) / 14500))
        / Real.sqrt κ := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using h.init_radius
  have hresult := Basin.basin_theorem (L := L.val) (η := η) (a := a) (ρ := ρ)
    hS hmu hmuL hLH hτ hd rfl hreach
    (by rw [htube]; exact h.A2_PL)
    (by rwa [htube]) (by rw [htube]; exact h.A3_grad)
    (by rwa [htube]) (by rwa [htube])
    rfl ha rfl hdist n
  rw [htube] at hresult
  have hiter := iterate_nesterovStep P.f η ρ (⟨P.x₀, 0⟩ : Basin.NesterovState d) n
  have hpair := congrArg (fun (p : ℝᵈ × ℝᵈ) => (p.1, p.1 + Real.sqrt η • p.2)) hiter
  change P.nesterov μ L n =
    ((Basin.nesterovSeqGen P.f η ρ ⟨P.x₀, 0⟩ n).x, Basin.look P.f η ρ ⟨P.x₀, 0⟩ n) at hpair
  rw [hpair]
  exact hresult
