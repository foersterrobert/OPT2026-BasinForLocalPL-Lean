import Basin.ArcAdd

/-!
# The dyadic refinement of a chord

Boissonnat–Lieutier–Wintraecken prove their metric characterization of the reach
by bisecting a chord of `S` again and again, each time replacing the midpoint of
a segment by its nearest point of `S`.  This file builds that construction and
establishes the invariant that makes it work:

  **the total arc length never increases under refinement.**

Concretely, `Basin.Federer.refineSeq` maps a sequence `x` of points of `S` to
the refined sequence

  `x₀, π(m(x₀,x₁)), x₁, π(m(x₁,x₂)), x₂, …`

and `Basin.Federer.sum_arcOf_refineSeq_le` says that
`∑ arcOf τ ‖xᵢ₊₁ - xᵢ‖` does not grow.  Iterating from the two-point sequence
`a, b, b, b, …` gives, at every level `k`,

  `∑_{i} arcOf τ ‖D k (i+1) - D k i‖ ≤ arcOf τ ‖b - a‖`,

and since a chord never exceeds its arc (`Basin.Federer.le_arcOf`) the *polygonal
length* at every level is bounded by `arcOf τ ‖b - a‖` — which is the chord–arc
bound, once a path is extracted.

Indexing by a sequence `ℕ → E d` rather than by `Fin (2^k + 1)` keeps the
bookkeeping linear: the tail of every sequence is constantly `b`, refinement
preserves that (because `π(b) = b`), and no index arithmetic modulo `2^k` is
ever needed.
-/

noncomputable section

open scoped Topology NNReal RealInnerProductSpace

namespace Basin

namespace Federer

variable {d : ℕ} {S : Set (E d)} {τ : ℝ}

/-! ## `arcOf` is monotone -/

theorem arcOf_nonneg {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) : 0 ≤ arcOf τ t := by
  rw [arcOf]
  have : 0 ≤ Real.arcsin (t / (2 * τ)) := Real.arcsin_nonneg.mpr (by positivity)
  positivity

/-- The sagitta never exceeds the half-chord. -/
theorem sagitta_le_half {τ δ : ℝ} (hτ : 0 < τ) (hδ0 : 0 ≤ δ) (hδτ : δ ≤ τ) :
    τ - Real.sqrt (τ ^ 2 - δ ^ 2) ≤ δ := by
  have hge : τ - δ ≤ Real.sqrt (τ ^ 2 - δ ^ 2) := by
    rcases le_total (τ - δ) 0 with h | h
    · linarith [Real.sqrt_nonneg (τ ^ 2 - δ ^ 2)]
    · have hsq : (τ - δ) ^ 2 ≤ τ ^ 2 - δ ^ 2 := by nlinarith
      have hle := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq h] at hle
  linarith

/-- The sagitta is quadratically small: `ρ ≤ δ²/τ`.  This is what makes the
refinement contract. -/
theorem sagitta_le_sq {τ δ : ℝ} (hτ : 0 < τ) (hδ0 : 0 ≤ δ) (hδτ : δ ≤ τ) :
    τ - Real.sqrt (τ ^ 2 - δ ^ 2) ≤ δ ^ 2 / τ := by
  set h : ℝ := Real.sqrt (τ ^ 2 - δ ^ 2) with hhdef
  have h0 : 0 ≤ h := Real.sqrt_nonneg _
  have hsq : h ^ 2 = τ ^ 2 - δ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hid : (τ - h) * (τ + h) = δ ^ 2 := by nlinarith [hsq]
  have hle : (τ - h) * τ ≤ δ ^ 2 := by nlinarith [hid, h0, sagitta_le_half hτ hδ0 hδτ]
  rw [le_div_iff₀ hτ]
  linarith [hle]

/-! ## The refinement operator -/

/-- One refinement: insert, between consecutive points, the nearest point of `S`
to their midpoint. -/
def refineSeq (hreach : HasReachAtLeast S τ) (x : ℕ → E d) : ℕ → E d := fun i =>
  if i % 2 = 0 then x (i / 2)
  else nearestPointOfReach hreach
    (x (i / 2) + (2 : ℝ)⁻¹ • (x (i / 2 + 1) - x (i / 2)))

theorem refineSeq_even (hreach : HasReachAtLeast S τ) (x : ℕ → E d) (j : ℕ) :
    refineSeq hreach x (2 * j) = x j := by
  have h1 : (2 * j) % 2 = 0 := by omega
  have h2 : (2 * j) / 2 = j := by omega
  simp only [refineSeq, h1, h2, ite_eq_left]

theorem refineSeq_odd (hreach : HasReachAtLeast S τ) (x : ℕ → E d) (j : ℕ) :
    refineSeq hreach x (2 * j + 1)
      = nearestPointOfReach hreach (x j + (2 : ℝ)⁻¹ • (x (j + 1) - x j)) := by
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  norm_num [refineSeq, h1, h2]

/-- The inserted point is the projection of a midpoint whose distance to `S`
is at most half the segment, hence well inside the reach tube. -/
theorem midpoint_infDist_le {u v : E d} (hu : u ∈ S) :
    Metric.infDist (u + (2 : ℝ)⁻¹ • (v - u)) S ≤ ‖v - u‖ / 2 := by
  have hd := Metric.infDist_le_dist_of_mem (x := u + (2 : ℝ)⁻¹ • (v - u)) hu
  rw [dist_eq_norm] at hd
  refine le_trans hd (le_of_eq ?_)
  have hrw : u + (2 : ℝ)⁻¹ • (v - u) - u = (2 : ℝ)⁻¹ • (v - u) := by abel
  rw [hrw, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < (2 : ℝ)⁻¹)]
  ring

/-- Refinement keeps the sequence inside `S`. -/
theorem refineSeq_mem (hreach : HasReachAtLeast S τ) {x : ℕ → E d}
    (hx : ∀ i, x i ∈ S) (hclose : ∀ i, ‖x (i + 1) - x i‖ ≤ τ) (i : ℕ) :
    refineSeq hreach x i ∈ S := by
  have hτ : 0 < τ := hreach.1
  rcases Nat.even_or_odd i with he | ho
  · obtain ⟨j, hj⟩ := he
    have hij : i = 2 * j := by omega
    rw [hij, refineSeq_even]; exact hx j
  · obtain ⟨j, hj⟩ := ho
    rw [hj, refineSeq_odd]
    refine nearestPointOfReach_mem hreach ?_
    have h := midpoint_infDist_le (v := x (j + 1)) (hx j)
    have := hclose j
    linarith [h]

/-- **Refinement does not lengthen a segment.**  Both new segments are at most
as long as the one they replace — immediate from the sagitta, which never
exceeds the half-chord. -/
theorem refineSeq_norm_le (hreach : HasReachAtLeast S τ) {x : ℕ → E d}
    (hx : ∀ i, x i ∈ S) (hclose : ∀ i, ‖x (i + 1) - x i‖ ≤ τ) (i : ℕ) :
    ‖refineSeq hreach x (i + 1) - refineSeq hreach x i‖
      ≤ ‖x (i / 2 + 1) - x (i / 2)‖ := by
  have hτ : 0 < τ := hreach.1
  -- the generic two-sided estimate at one segment
  have key : ∀ j : ℕ,
      ‖x j - nearestPointOfReach hreach
          (x j + (2 : ℝ)⁻¹ • (x (j + 1) - x j))‖ ≤ ‖x (j + 1) - x j‖ ∧
      ‖x (j + 1) - nearestPointOfReach hreach
          (x j + (2 : ℝ)⁻¹ • (x (j + 1) - x j))‖ ≤ ‖x (j + 1) - x j‖ := by
    intro j
    set s : ℝ := ‖x (j + 1) - x j‖ with hsdef
    have hs0 : 0 ≤ s := norm_nonneg _
    have hsτ : s ≤ τ := hclose j
    set m : E d := x j + (2 : ℝ)⁻¹ • (x (j + 1) - x j) with hmdef
    set p : E d := nearestPointOfReach hreach m with hpdef
    have hmτ : Metric.infDist m S < τ := by
      have := midpoint_infDist_le (v := x (j + 1)) (hx j)
      rw [← hmdef, ← hsdef] at this; linarith
    have hsag : ‖p - m‖ ≤ τ - Real.sqrt (τ ^ 2 - (s / 2) ^ 2) := by
      have hnorm : ‖p - m‖ = Metric.infDist m S := by
        rw [hpdef, ← norm_neg, neg_sub]
        exact nearestPointOfReach_norm_eq_infDist hreach hmτ
      rw [hnorm, hsdef]
      exact infDist_midpoint_le hreach (hx j) (hx (j + 1)) (by linarith)
    have hhalf : τ - Real.sqrt (τ ^ 2 - (s / 2) ^ 2) ≤ s / 2 :=
      sagitta_le_half hτ (by linarith) (by linarith)
    constructor
    · have h := dist_midpoint_proj_le (τ := τ) (a := x j) (b := x (j + 1)) (p := p)
        (by rw [← hmdef, ← hsdef] at *; exact hsag)
      rw [← hsdef] at h
      linarith [h, hhalf]
    · -- the same estimate with the roles of the endpoints exchanged
      have hmsym : m = x (j + 1) + (2 : ℝ)⁻¹ • (x j - x (j + 1)) := by
        rw [hmdef]; module
      have hssym : ‖x j - x (j + 1)‖ = s := by rw [hsdef, norm_sub_rev]
      have h := dist_midpoint_proj_le (τ := τ) (a := x (j + 1)) (b := x j) (p := p)
        (by rw [← hmsym, hssym]; exact hsag)
      rw [hssym] at h
      linarith [h, hhalf]
  rcases Nat.even_or_odd i with he | ho
  · obtain ⟨k, hk⟩ := he
    have hik : i = 2 * k := by omega
    have hdiv : i / 2 = k := by omega
    have hsucc : i + 1 = 2 * k + 1 := by omega
    rw [hik, hdiv] at *
    rw [hsucc, refineSeq_odd, refineSeq_even, norm_sub_rev]
    exact (key k).1
  · obtain ⟨k, hk⟩ := ho
    have hik : i = 2 * k + 1 := hk
    have hdiv : i / 2 = k := by omega
    have hsucc : i + 1 = 2 * (k + 1) := by omega
    rw [hik, hdiv] at *
    rw [hsucc, refineSeq_even, refineSeq_odd]
    exact (key k).2

/-- **Refinement contracts.**  When every segment is at most `τ/2`, refinement
shortens each of them by a factor `3/4`: the half-chord is exactly halved, and
the sagitta it adds back is quadratically small. -/
theorem refineSeq_norm_le_contract (hreach : HasReachAtLeast S τ) {x : ℕ → E d}
    (hx : ∀ i, x i ∈ S) {s₀ : ℝ} (hs₀ : s₀ ≤ τ / 2)
    (hbd : ∀ i, ‖x (i + 1) - x i‖ ≤ s₀) (i : ℕ) :
    ‖refineSeq hreach x (i + 1) - refineSeq hreach x i‖ ≤ 3 / 4 * s₀ := by
  have hτ : 0 < τ := hreach.1
  have hs₀0 : 0 ≤ s₀ := le_trans (norm_nonneg _) (hbd 0)
  have hcl : ∀ i, ‖x (i + 1) - x i‖ ≤ τ := fun i => by
    have := hbd i; linarith
  -- the two-sided estimate, with the quadratic sagitta
  have key : ∀ j : ℕ,
      ‖x j - nearestPointOfReach hreach
          (x j + (2 : ℝ)⁻¹ • (x (j + 1) - x j))‖ ≤ 3 / 4 * s₀ ∧
      ‖x (j + 1) - nearestPointOfReach hreach
          (x j + (2 : ℝ)⁻¹ • (x (j + 1) - x j))‖ ≤ 3 / 4 * s₀ := by
    intro j
    set s : ℝ := ‖x (j + 1) - x j‖ with hsdef
    have hs0 : 0 ≤ s := norm_nonneg _
    have hss₀ : s ≤ s₀ := hbd j
    have hsτ : s ≤ τ := hcl j
    set m : E d := x j + (2 : ℝ)⁻¹ • (x (j + 1) - x j) with hmdef
    set p : E d := nearestPointOfReach hreach m with hpdef
    have hmτ : Metric.infDist m S < τ := by
      have := midpoint_infDist_le (v := x (j + 1)) (hx j)
      rw [← hmdef, ← hsdef] at this; linarith
    have hsag : ‖p - m‖ ≤ τ - Real.sqrt (τ ^ 2 - (s / 2) ^ 2) := by
      have hnorm : ‖p - m‖ = Metric.infDist m S := by
        rw [hpdef, ← norm_neg, neg_sub]
        exact nearestPointOfReach_norm_eq_infDist hreach hmτ
      rw [hnorm, hsdef]
      exact infDist_midpoint_le hreach (hx j) (hx (j + 1)) (by linarith)
    -- `ρ ≤ (s/2)²/τ ≤ s/8` because `s ≤ τ/2`
    have hquad : τ - Real.sqrt (τ ^ 2 - (s / 2) ^ 2) ≤ s / 8 := by
      have h := sagitta_le_sq hτ (by linarith : (0:ℝ) ≤ s / 2) (by linarith)
      have hle : (s / 2) ^ 2 / τ ≤ s / 8 := by
        rw [div_le_iff₀ hτ]
        nlinarith [hs0, hss₀, hs₀, hτ]
      linarith
    constructor
    · have h := dist_midpoint_proj_le (τ := τ) (a := x j) (b := x (j + 1)) (p := p)
        (by rw [← hmdef, ← hsdef] at *; exact hsag)
      rw [← hsdef] at h
      linarith [h, hquad, hss₀]
    · have hmsym : m = x (j + 1) + (2 : ℝ)⁻¹ • (x j - x (j + 1)) := by
        rw [hmdef]; module
      have hssym : ‖x j - x (j + 1)‖ = s := by rw [hsdef, norm_sub_rev]
      have h := dist_midpoint_proj_le (τ := τ) (a := x (j + 1)) (b := x j) (p := p)
        (by rw [← hmsym, hssym]; exact hsag)
      rw [hssym] at h
      linarith [h, hquad, hss₀]
  rcases Nat.even_or_odd i with he | ho
  · obtain ⟨k, hk⟩ := he
    have hik : i = 2 * k := by omega
    have hsucc : i + 1 = 2 * k + 1 := by omega
    rw [hik] at *
    rw [hsucc, refineSeq_odd, refineSeq_even, norm_sub_rev]
    exact (key k).1
  · obtain ⟨k, hk⟩ := ho
    have hik : i = 2 * k + 1 := hk
    have hsucc : i + 1 = 2 * (k + 1) := by omega
    rw [hik] at *
    rw [hsucc, refineSeq_even, refineSeq_odd]
    exact (key k).2

/-! ## The invariant: total arc length does not increase -/

/-- **One refinement does not increase the total arc length.** -/
theorem sum_arcOf_refineSeq_le (hreach : HasReachAtLeast S τ) {x : ℕ → E d}
    (hx : ∀ i, x i ∈ S) (hclose : ∀ i, ‖x (i + 1) - x i‖ ≤ τ) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n),
        arcOf τ ‖refineSeq hreach x (i + 1) - refineSeq hreach x i‖
      ≤ ∑ j ∈ Finset.range n, arcOf τ ‖x (j + 1) - x j‖ := by
  induction n with
  | zero => simp
  | succ m ih =>
      have hsplit : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ (n := m)]
      have he : refineSeq hreach x (2 * m) = x m := refineSeq_even hreach x m
      have ho : refineSeq hreach x (2 * m + 1)
          = nearestPointOfReach hreach (x m + (2 : ℝ)⁻¹ • (x (m + 1) - x m)) :=
        refineSeq_odd hreach x m
      have he' : refineSeq hreach x (2 * m + 1 + 1) = x (m + 1) := by
        have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [this, refineSeq_even]
      rw [he, ho, he']
      have hpair := arcOf_add_le hreach (hx m) (hx (m + 1)) (hclose m)
      have hrw : ‖nearestPointOfReach hreach
            (x m + (2 : ℝ)⁻¹ • (x (m + 1) - x m)) - x m‖
          = ‖x m - nearestPointOfReach hreach
            (x m + (2 : ℝ)⁻¹ • (x (m + 1) - x m))‖ := norm_sub_rev _ _
      rw [hrw]
      linarith [ih, hpair]

/-- The level-`k` dyadic refinement of the two-point sequence `a, b, b, …`. -/
def dyadicSeq (hreach : HasReachAtLeast S τ) (a b : E d) (k : ℕ) : ℕ → E d :=
  (refineSeq hreach)^[k] (fun i => if i = 0 then a else b)

theorem dyadicSeq_zero (hreach : HasReachAtLeast S τ) (a b : E d) :
    dyadicSeq hreach a b 0 = fun i => if i = 0 then a else b := rfl

theorem dyadicSeq_succ (hreach : HasReachAtLeast S τ) (a b : E d) (k : ℕ) :
    dyadicSeq hreach a b (k + 1) = refineSeq hreach (dyadicSeq hreach a b k) := by
  rw [dyadicSeq, dyadicSeq, Function.iterate_succ_apply']

/-- Every dyadic point lies in `S`, and no segment is longer than the original
chord. -/
theorem dyadicSeq_spec (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ) (k : ℕ) :
    (∀ i, dyadicSeq hreach a b k i ∈ S) ∧
      (∀ i, ‖dyadicSeq hreach a b k (i + 1) - dyadicSeq hreach a b k i‖
        ≤ ‖b - a‖) := by
  induction k with
  | zero =>
      constructor
      · intro i; rw [dyadicSeq_zero]; by_cases h : i = 0 <;> simp [h, ha, hb]
      · intro i
        rw [dyadicSeq_zero]
        by_cases h : i = 0
        · simp [h]
        · simp [h]
  | succ m ih =>
      obtain ⟨hmem, hlen⟩ := ih
      have hcl : ∀ i, ‖dyadicSeq hreach a b m (i + 1)
          - dyadicSeq hreach a b m i‖ ≤ τ := fun i => le_trans (hlen i) hab
      constructor
      · intro i
        rw [dyadicSeq_succ]
        exact refineSeq_mem hreach hmem hcl i
      · intro i
        rw [dyadicSeq_succ]
        exact le_trans (refineSeq_norm_le hreach hmem hcl i) (hlen _)

/-- **The polygonal arc length is bounded at every level.** -/
theorem sum_arcOf_dyadicSeq_le (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ) (k n : ℕ) :
    ∑ i ∈ Finset.range n,
        arcOf τ ‖dyadicSeq hreach a b k (i + 1) - dyadicSeq hreach a b k i‖
      ≤ arcOf τ ‖b - a‖ := by
  have hτ : 0 < τ := hreach.1
  induction k generalizing n with
  | zero =>
      -- the level-0 sequence has a single nonzero segment
      have hterm : ∀ i, arcOf τ ‖dyadicSeq hreach a b 0 (i + 1)
          - dyadicSeq hreach a b 0 i‖
          = if i = 0 then arcOf τ ‖b - a‖ else 0 := by
        intro i
        rw [dyadicSeq_zero]
        by_cases h : i = 0
        · simp [h, arcOf]
        · simp [h, arcOf]
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simp only [Finset.range_zero, Finset.sum_empty]
        exact arcOf_nonneg hτ (norm_nonneg _)
      · rw [Finset.sum_ite_eq' (Finset.range n) 0 (fun _ => arcOf τ ‖b - a‖)]
        simp [Finset.mem_range, hn]
  | succ m ih =>
      obtain ⟨hmem, hlen⟩ := dyadicSeq_spec hreach ha hb hab m
      have hcl : ∀ i, ‖dyadicSeq hreach a b m (i + 1)
          - dyadicSeq hreach a b m i‖ ≤ τ := fun i => le_trans (hlen i) hab
      -- pad `n` up to an even number
      have hpad : ∑ i ∈ Finset.range n,
          arcOf τ ‖dyadicSeq hreach a b (m + 1) (i + 1)
            - dyadicSeq hreach a b (m + 1) i‖
          ≤ ∑ i ∈ Finset.range (2 * n),
            arcOf τ ‖dyadicSeq hreach a b (m + 1) (i + 1)
              - dyadicSeq hreach a b (m + 1) i‖ := by
        have hsub : Finset.range n ⊆ Finset.range (2 * n) := by
          intro i hi
          simp only [Finset.mem_range] at hi ⊢
          omega
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro i _ _
        exact arcOf_nonneg hτ (norm_nonneg _)
      refine le_trans hpad ?_
      have hstep : ∑ i ∈ Finset.range (2 * n),
          arcOf τ ‖dyadicSeq hreach a b (m + 1) (i + 1)
            - dyadicSeq hreach a b (m + 1) i‖
          ≤ ∑ j ∈ Finset.range n,
            arcOf τ ‖dyadicSeq hreach a b m (j + 1)
              - dyadicSeq hreach a b m j‖ := by
        rw [dyadicSeq_succ]
        exact sum_arcOf_refineSeq_le hreach hmem hcl n
      exact le_trans hstep (ih n)

/-! ## Convergence of the dyadic points -/

/-- The projection fixes points of `S`. -/
theorem nearestPointOfReach_eq_self (hreach : HasReachAtLeast S τ) {b : E d}
    (hb : b ∈ S) : nearestPointOfReach hreach b = b := by
  have h0 : Metric.infDist b S = 0 := Metric.infDist_zero_of_mem hb
  have hlt : Metric.infDist b S < τ := by rw [h0]; exact hreach.1
  have hnorm : ‖b - nearestPointOfReach hreach b‖ = Metric.infDist b S :=
    nearestPointOfReach_norm_eq_infDist hreach hlt
  rw [h0] at hnorm
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

/-- Past index `2^k` the level-`k` sequence is constantly `b`; in particular the
polygon really does end at `b`. -/
theorem dyadicSeq_eq_of_ge (hreach : HasReachAtLeast S τ) {a b : E d}
    (hb : b ∈ S) (k : ℕ) : ∀ i, 2 ^ k ≤ i → dyadicSeq hreach a b k i = b := by
  induction k with
  | zero =>
      intro i hi
      rw [dyadicSeq_zero]
      have : i ≠ 0 := by simpa using Nat.one_le_iff_ne_zero.mp (by simpa using hi)
      simp [this]
  | succ m ih =>
      intro i hi
      rw [dyadicSeq_succ]
      rcases Nat.even_or_odd i with he | ho
      · obtain ⟨j, hj⟩ := he
        have hij : i = 2 * j := by omega
        have hjm : 2 ^ m ≤ j := by
          rw [hij] at hi; rw [pow_succ] at hi; omega
        rw [hij, refineSeq_even]
        exact ih j hjm
      · obtain ⟨j, hj⟩ := ho
        have hij : i = 2 * j + 1 := hj
        have hjm : 2 ^ m ≤ j := by
          rw [hij] at hi; rw [pow_succ] at hi; omega
        rw [hij, refineSeq_odd, ih j hjm, ih (j + 1) (by omega)]
        have hmid : b + (2 : ℝ)⁻¹ • (b - b) = b := by simp
        rw [hmid]
        exact nearestPointOfReach_eq_self hreach hb

/-- The polygon starts at `a`. -/
theorem dyadicSeq_zero_eq (hreach : HasReachAtLeast S τ) {a b : E d} (k : ℕ) :
    dyadicSeq hreach a b k 0 = a := by
  induction k with
  | zero => rw [dyadicSeq_zero]; simp
  | succ m ih =>
      rw [dyadicSeq_succ]
      have h0 : (0 : ℕ) = 2 * 0 := by omega
      rw [h0, refineSeq_even]
      exact ih

/-- **The dyadic points converge**: at level `k` every segment is at most
`(3/4)^k‖b-a‖`. -/
theorem dyadicSeq_norm_le_pow (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ / 2) (k : ℕ) :
    ∀ i, ‖dyadicSeq hreach a b k (i + 1) - dyadicSeq hreach a b k i‖
      ≤ (3 / 4) ^ k * ‖b - a‖ := by
  have hτ : 0 < τ := hreach.1
  have habτ : ‖b - a‖ ≤ τ := by linarith
  induction k with
  | zero =>
      intro i
      simpa using (dyadicSeq_spec hreach ha hb habτ 0).2 i
  | succ m ih =>
      intro i
      obtain ⟨hmem, -⟩ := dyadicSeq_spec hreach ha hb habτ m
      have hs₀ : (3 / 4 : ℝ) ^ m * ‖b - a‖ ≤ τ / 2 := by
        have hp1 : (3 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [norm_nonneg (b - a), hab]
      rw [dyadicSeq_succ]
      have := refineSeq_norm_le_contract hreach hmem hs₀ ih i
      calc ‖refineSeq hreach (dyadicSeq hreach a b m) (i + 1)
            - refineSeq hreach (dyadicSeq hreach a b m) i‖
          ≤ 3 / 4 * ((3 / 4 : ℝ) ^ m * ‖b - a‖) := this
        _ = (3 / 4 : ℝ) ^ (m + 1) * ‖b - a‖ := by rw [pow_succ]; ring

end Federer

end Basin

end
