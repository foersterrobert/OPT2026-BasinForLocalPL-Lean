import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The ambient space, the objective, and Nesterov's method

The vocabulary the development runs on: the Euclidean ambient space, the
solution set `argminSet` and its value `fStar`, the metric tube, positive
reach, and Nesterov's method in velocity form together with the Lyapunov
function `lyapunovOfState` and its constituents.

Imports Mathlib only.
-/

noncomputable section

open scoped Topology NNReal

namespace Basin

variable {d : ℕ}

/-! ## Ambient space and the optimization problem (`Core.Defs`) -/

/-- The ambient Euclidean space ℝ^d. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The set of global minimizers of f. -/
def argminSet (f : E d → ℝ) : Set (E d) :=
  {x | ∀ y, f x ≤ f y}

/-- The infimal value f⋆ = inf_x f(x). -/
def fStar (f : E d → ℝ) : ℝ := iInf f

/-- The open metric tube of radius `r` around a set. -/
def openMetricTube (S : Set (E d)) (r : ℝ) : Set (E d) :=
  {x | Metric.infDist x S < r}

/-- A set has reach at least `τ` if every point at distance less than `τ` has a
unique nearest point in the set. -/
def HasReachAtLeast (S : Set (E d)) (τ : ℝ) : Prop :=
  0 < τ ∧
    ∀ x : E d, Metric.infDist x S < τ →
      ∃! p : E d, p ∈ S ∧ dist x p = Metric.infDist x S

/-! ## Modified Nesterov scheme (`Core.NesterovScheme`) -/

/-- State of the modified Nesterov scheme: position x and velocity v. -/
structure NesterovState (d : ℕ) where
  x : E d
  v : E d

/-- The look-ahead point x' = x + √η · v. -/
def NesterovState.lookahead (s : NesterovState d) (η : ℝ) : E d :=
  s.x + Real.sqrt η • s.v

/-- One step of the modified Nesterov scheme:
    x' = x + √η · v       (look-ahead)
    g  = ∇f(x')            (gradient at look-ahead)
    x₊ = x' - η · g       (gradient step)
    v₊ = ρ(v - √η · g)    (momentum update)
-/
def nesterovStep (f : E d → ℝ) (η ρ : ℝ) (s : NesterovState d) : NesterovState d :=
  let x' := s.lookahead η
  let g := gradient f x'
  { x := x' - η • g
    v := ρ • (s.v - Real.sqrt η • g) }

/-! ## Generalized Nesterov sequence (`Core.NesterovSeqGen`) -/

/-- Generalized Nesterov sequence starting from an arbitrary initial state s₀. -/
def nesterovSeqGen (f : E d → ℝ) (η ρ : ℝ) (s₀ : NesterovState d) :
    ℕ → NesterovState d
  | 0     => s₀
  | n + 1 => nesterovStep f η ρ (nesterovSeqGen f η ρ s₀ n)

theorem nesterovSeqGen_succ (f : E d → ℝ) (η ρ : ℝ) (s₀ : NesterovState d) (n : ℕ) :
    nesterovSeqGen f η ρ s₀ (n + 1) = nesterovStep f η ρ (nesterovSeqGen f η ρ s₀ n) :=
  rfl

/-- Normal displacement for a given state: e = x' − π(x'). -/
def normalDispOfState (π : E d → E d) (η : ℝ) (s : NesterovState d) : E d :=
  let x' := s.lookahead η
  x' - π x'

/-- Auxiliary variable for a given state: u = P⊥v + √μ'·e. -/
def auxVarOfState (P : E d →L[ℝ] E d) (μ' : ℝ) (π : E d → E d) (η : ℝ)
    (s : NesterovState d) : E d :=
  let e := normalDispOfState π η s
  (s.v - P s.v) + Real.sqrt μ' • e

/-- Curvature error for a step: ξ = e' − e − P⊥h. -/
def curvatureErrorOfState (P : E d → E d) (π : E d → E d) (f : E d → ℝ)
    (η ρ : ℝ) (s : NesterovState d) : E d :=
  let s' := nesterovStep f η ρ s
  let e  := normalDispOfState π η s
  let e' := normalDispOfState π η s'
  let h  := s'.lookahead η - s.lookahead η
  e' - e - (h - P h)

/-- Step displacement h = x'_{n+1} − x'_n for a given state. -/
def stepDispOfState (f : E d → ℝ) (η ρ : ℝ) (s : NesterovState d) : E d :=
  let s' := nesterovStep f η ρ s
  s'.lookahead η - s.lookahead η

/-- State-based Lyapunov function:
    L(s) = (f(x) − f⋆) + ½‖u‖² + λ‖Pv‖²
    where u = P⊥v + √μ'·e, λ = (1+a)²/(2(1−a)), a = √(μ'·η). -/
def lyapunovOfState (P : E d →L[ℝ] E d) (μ' : ℝ) (π : E d → E d)
    (f : E d → ℝ) (η : ℝ) (s : NesterovState d) : ℝ :=
  let u := auxVarOfState P μ' π η s
  let a := Real.sqrt (μ' * η)
  let lam := (1 + a) ^ 2 / (2 * (1 - a))
  (f s.x - fStar f) + ‖u‖ ^ 2 / 2 + lam * ‖P s.v‖ ^ 2

end Basin

end
