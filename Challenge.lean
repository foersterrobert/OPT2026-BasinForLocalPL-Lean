import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.Thickening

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

/-- Main Theorem (Explicit basin). -/
theorem local_acceleration (h : P.Admissible μ L) (n : ℕ) :
    let (xₙ, x'ₙ) := P.nesterov μ L n
    xₙ ∈ U        -- the iterate stays in U
      ∧ x'ₙ ∈ U   -- the gradient is evaluated in U
      ∧ P.f xₙ - f⋆ ≤ 2 * Real.exp (-(n : ℝ) / (3 * Real.sqrt κ)) * (P.f P.x₀ - f⋆) := by
  sorry
