import Basin.Dyadic

/-!
# The chord–arc theorem — Boissonnat–Lieutier–Wintraecken, Lemma 3

  `d_S(a,b) ≤ 2τ·arcsin(‖b-a‖/(2τ))`   for `a, b ∈ S`, `‖b-a‖ ≤ τ/2`,

with `d_S` the intrinsic distance of `Basin/IntrinsicDist.lean`.  This is the
statement the paper cites, and this file proves it by extracting the limit of
the dyadic refinements of `Basin/Dyadic.lean`.

`Basin/Dyadic.lean` builds, for every level `k`, a polygon `D_k` inscribed in the
chord `[a,b]` with vertices in `S`, and proves the two facts the limit needs:

* the polygonal arc length never increases under refinement
  (`Basin.Federer.sum_arcOf_dyadicSeq_le`), so every level-`k` polygon is shorter
  than `arcOf τ ‖b-a‖`;
* refinement contracts (`Basin.Federer.dyadicSeq_norm_le_pow`), so the level-`k`
  segments are shorter than `(3/4)^k‖b-a‖`.

**The limit path.**  Read the level-`k` polygon as the *step* function
`dyadicPath k t = D_k ⌊t·2^k⌋` on `[0,1]`.  Consecutive levels agree up to one
segment — `D_{k+1}(2i) = D_k(i)`, and `⌊t·2^{k+1}⌋` is `2⌊t·2^k⌋` or
`2⌊t·2^k⌋+1` — so `‖dyadicPath (k+1) t - dyadicPath k t‖ ≤ (3/4)^{k+1}‖b-a‖`
*uniformly in `t`*, and the sequence is uniformly Cauchy.  Its limit
`Basin.Federer.dyadicLimit` is the path:

* it lands in `S`, because every `dyadicPath k t` does and `S` is closed
  (`Basin.Federer.HasReachAtLeast.isClosed`);
* it runs from `a` to `b`, because every `dyadicPath k` does;
* it is continuous — the approximants are within `3(3/4)^k‖b-a‖` of it and jump
  by at most `(3/4)^k‖b-a‖`, so `(3/4)^k` is a modulus of continuity at scale
  `2^{-k}`.  No equicontinuity or Arzelà–Ascoli is needed: the modulus is
  explicit.

**Its length.**  A sample `u₀ ≤ ⋯ ≤ u_n` of `[0,1]` is carried by
`t ↦ ⌊t·2^k⌋` to a monotone sample of the level-`k` vertex indices, and
sampling a polygon never lengthens it
(`Basin.Federer.sum_norm_sub_comp_le`), so the sampled sum for `dyadicPath k` is
at most the full level-`k` polygonal length, hence at most `arcOf τ ‖b-a‖`.
Letting `k → ∞` at a *fixed* sample — a finite sum, so no interchange of limits
is involved — gives the same bound for `dyadicLimit`, and `eVariationOn` is the
supremum over samples.

The hypothesis is `‖b-a‖ ≤ τ/2`, which is the range in which the refinement
contracts and exactly the range in which (R2) uses the theorem.
-/

noncomputable section

open scoped Topology NNReal ENNReal RealInnerProductSpace

open Filter

namespace Basin

namespace Federer

variable {d : ℕ} {S : Set (E d)} {τ : ℝ}

/-! ## Chords of a polygon -/

/-- A chord of a polygon is no longer than the piece of the polygon it spans. -/
theorem norm_sub_le_sum_Ico (x : ℕ → E d) {i j : ℕ} (hij : i ≤ j) :
    ‖x j - x i‖ ≤ ∑ l ∈ Finset.Ico i j, ‖x (l + 1) - x l‖ := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn]
      have hsplit : x (n + 1) - x i = (x n - x i) + (x (n + 1) - x n) := by abel
      calc ‖x (n + 1) - x i‖ ≤ ‖x n - x i‖ + ‖x (n + 1) - x n‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ (∑ l ∈ Finset.Ico i n, ‖x (l + 1) - x l‖) + ‖x (n + 1) - x n‖ := by
            linarith [ih]

/-- **Sampling a polygon never lengthens it.**  Reading a polygon at a monotone
sequence of vertex indices gives a shorter polygon. -/
theorem sum_norm_sub_comp_le (x : ℕ → E d) {m : ℕ → ℕ} (hm : Monotone m) (n : ℕ) :
    ∑ i ∈ Finset.range n, ‖x (m (i + 1)) - x (m i)‖
      ≤ ∑ l ∈ Finset.Ico (m 0) (m n), ‖x (l + 1) - x l‖ := by
  induction n with
  | zero => simp
  | succ p ih =>
      have h1 : m 0 ≤ m p := hm (Nat.zero_le p)
      have h2 : m p ≤ m (p + 1) := hm (Nat.le_succ p)
      have hcons := Finset.sum_Ico_consecutive (fun l => ‖x (l + 1) - x l‖) h1 h2
      have hchord := norm_sub_le_sum_Ico x h2
      rw [Finset.sum_range_succ]
      linarith [ih, hchord, hcons]

/-! ## The dyadic polygons as step functions -/

/-- The level-`k` dyadic polygon read as a step function of `t ∈ [0,1]`: its
value at `t` is the dyadic point of index `⌊t·2^k⌋`. -/
def dyadicPath (hreach : HasReachAtLeast S τ) (a b : E d) (k : ℕ) (t : ℝ) : E d :=
  dyadicSeq hreach a b k ⌊t * 2 ^ k⌋₊

theorem dyadicPath_mem (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ) (k : ℕ) (t : ℝ) :
    dyadicPath hreach a b k t ∈ S :=
  (dyadicSeq_spec hreach ha hb hab k).1 _

theorem dyadicPath_zero (hreach : HasReachAtLeast S τ) (a b : E d) (k : ℕ) :
    dyadicPath hreach a b k 0 = a := by
  rw [dyadicPath]
  norm_num [dyadicSeq_zero_eq]

theorem dyadicPath_one (hreach : HasReachAtLeast S τ) {a b : E d} (hb : b ∈ S)
    (k : ℕ) : dyadicPath hreach a b k 1 = b := by
  have hcast : (1 : ℝ) * 2 ^ k = ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
  rw [dyadicPath, hcast, Nat.floor_natCast]
  exact dyadicSeq_eq_of_ge hreach hb k _ le_rfl

/-- Refinement leaves the even-indexed points alone. -/
theorem dyadicSeq_succ_even (hreach : HasReachAtLeast S τ) (a b : E d) (k i : ℕ) :
    dyadicSeq hreach a b (k + 1) (2 * i) = dyadicSeq hreach a b k i := by
  rw [dyadicSeq_succ, refineSeq_even]

/-- One level of refinement doubles the index, up to one. -/
theorem floor_two_mul_cases {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ⌊t * 2 ^ (k + 1)⌋₊ = 2 * ⌊t * 2 ^ k⌋₊ ∨
      ⌊t * 2 ^ (k + 1)⌋₊ = 2 * ⌊t * 2 ^ k⌋₊ + 1 := by
  have hx0 : (0 : ℝ) ≤ t * 2 ^ k := by positivity
  have hxx : t * 2 ^ (k + 1) = 2 * (t * 2 ^ k) := by ring
  have hlow : 2 * ⌊t * 2 ^ k⌋₊ ≤ ⌊t * 2 ^ (k + 1)⌋₊ := by
    refine Nat.le_floor ?_
    rw [hxx]
    push_cast
    linarith [Nat.floor_le hx0]
  have hhigh : ⌊t * 2 ^ (k + 1)⌋₊ < 2 * ⌊t * 2 ^ k⌋₊ + 2 := by
    rw [Nat.floor_lt (by rw [hxx]; linarith)]
    push_cast
    rw [hxx]
    linarith [Nat.lt_floor_add_one (t * 2 ^ k)]
  omega

/-- **The approximants are uniformly Cauchy.**  Consecutive levels differ by at
most one dyadic segment, whose length is `(3/4)^{k+1}‖b-a‖`. -/
theorem dyadicPath_succ_dist (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ / 2) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖dyadicPath hreach a b k t - dyadicPath hreach a b (k + 1) t‖
      ≤ (3 / 4 : ℝ) ^ (k + 1) * ‖b - a‖ := by
  have heven := dyadicSeq_succ_even hreach a b k ⌊t * 2 ^ k⌋₊
  rcases floor_two_mul_cases ht k with h | h
  · rw [dyadicPath, dyadicPath, h, heven, sub_self, norm_zero]
    positivity
  · rw [dyadicPath, dyadicPath, h, ← heven, norm_sub_rev]
    exact dyadicSeq_norm_le_pow hreach ha hb hab (k + 1) (2 * ⌊t * 2 ^ k⌋₊)

/-- Two nearby parameters land on the same dyadic segment, or on neighbours. -/
theorem dyadicPath_dist_same_level (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ / 2) (k : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hlt : t * 2 ^ k < s * 2 ^ k + 1) :
    ‖dyadicPath hreach a b k t - dyadicPath hreach a b k s‖
      ≤ (3 / 4 : ℝ) ^ k * ‖b - a‖ := by
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  have hs0 : (0 : ℝ) ≤ s * 2 ^ k := by positivity
  have hmono : s * 2 ^ k ≤ t * 2 ^ k := by nlinarith [hpow]
  have ht0 : (0 : ℝ) ≤ t * 2 ^ k := le_trans hs0 hmono
  have hij : ⌊s * 2 ^ k⌋₊ ≤ ⌊t * 2 ^ k⌋₊ := Nat.floor_mono hmono
  have hji : ⌊t * 2 ^ k⌋₊ < ⌊s * 2 ^ k⌋₊ + 2 := by
    rw [Nat.floor_lt ht0]
    push_cast
    linarith [Nat.lt_floor_add_one (s * 2 ^ k)]
  rcases (by omega : ⌊t * 2 ^ k⌋₊ = ⌊s * 2 ^ k⌋₊ ∨
      ⌊t * 2 ^ k⌋₊ = ⌊s * 2 ^ k⌋₊ + 1) with h | h
  · rw [dyadicPath, dyadicPath, h, sub_self, norm_zero]
    positivity
  · rw [dyadicPath, dyadicPath, h]
    exact dyadicSeq_norm_le_pow hreach ha hb hab k _

/-! ## The limit path -/

/-- **The limit of the dyadic refinements.**  The uniform limit of the level-`k`
step paths; this is the curve the chord–arc theorem needs. -/
def dyadicLimit (hreach : HasReachAtLeast S τ) (a b : E d) (t : ℝ) : E d :=
  limUnder atTop (fun k => dyadicPath hreach a b k t)

theorem dyadicPath_cauchySeq (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ / 2) {t : ℝ} (ht : 0 ≤ t) :
    CauchySeq (fun k => dyadicPath hreach a b k t) := by
  refine cauchySeq_of_le_geometric (3 / 4 : ℝ) (3 / 4 * ‖b - a‖) (by norm_num) ?_
  intro k
  rw [dist_eq_norm]
  refine le_trans (dyadicPath_succ_dist hreach ha hb hab k ht) (le_of_eq ?_)
  rw [pow_succ]
  ring

theorem tendsto_dyadicPath (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ / 2) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => dyadicPath hreach a b k t) atTop
      (𝓝 (dyadicLimit hreach a b t)) :=
  (dyadicPath_cauchySeq hreach ha hb hab ht).tendsto_limUnder

/-- The level-`k` approximant is within `3(3/4)^k‖b-a‖` of the limit. -/
theorem dyadicPath_dist_limit (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ / 2) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ‖dyadicPath hreach a b k t - dyadicLimit hreach a b t‖
      ≤ 3 * (3 / 4 : ℝ) ^ k * ‖b - a‖ := by
  have hgeo : ∀ n : ℕ, dist (dyadicPath hreach a b n t) (dyadicPath hreach a b (n + 1) t)
      ≤ 3 / 4 * ‖b - a‖ * (3 / 4 : ℝ) ^ n := by
    intro n
    rw [dist_eq_norm]
    refine le_trans (dyadicPath_succ_dist hreach ha hb hab n ht) (le_of_eq ?_)
    rw [pow_succ]; ring
  have h := dist_le_of_le_geometric_of_tendsto (3 / 4 : ℝ) (3 / 4 * ‖b - a‖)
    (by norm_num) hgeo (tendsto_dyadicPath hreach ha hb hab ht) k
  rw [dist_eq_norm] at h
  refine le_trans h (le_of_eq ?_)
  norm_num
  ring

theorem dyadicLimit_mem (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ / 2) {t : ℝ} (ht : 0 ≤ t) :
    dyadicLimit hreach a b t ∈ S := by
  have habτ : ‖b - a‖ ≤ τ := by linarith [hreach.1, hab]
  exact hreach.isClosed.mem_of_tendsto (tendsto_dyadicPath hreach ha hb hab ht)
    (Eventually.of_forall fun k => dyadicPath_mem hreach ha hb habτ k t)

theorem dyadicLimit_zero (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ / 2) :
    dyadicLimit hreach a b 0 = a := by
  refine tendsto_nhds_unique (tendsto_dyadicPath hreach ha hb hab le_rfl) ?_
  simp only [dyadicPath_zero]
  exact tendsto_const_nhds

theorem dyadicLimit_one (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ / 2) :
    dyadicLimit hreach a b 1 = b := by
  refine tendsto_nhds_unique (tendsto_dyadicPath hreach ha hb hab zero_le_one) ?_
  simp only [dyadicPath_one hreach hb]
  exact tendsto_const_nhds

/-- **The explicit modulus of continuity.**  `(3/4)^k` at scale `2^{-k}`. -/
theorem dyadicLimit_dist_le (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ / 2) (k : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : |t - s| * 2 ^ k < 1) :
    ‖dyadicLimit hreach a b t - dyadicLimit hreach a b s‖
      ≤ 7 * (3 / 4 : ℝ) ^ k * ‖b - a‖ := by
  -- the one-sided estimate, then the symmetry
  have key : ∀ s' t' : ℝ, 0 ≤ s' → s' ≤ t' → t' * 2 ^ k < s' * 2 ^ k + 1 →
      ‖dyadicLimit hreach a b t' - dyadicLimit hreach a b s'‖
        ≤ 7 * (3 / 4 : ℝ) ^ k * ‖b - a‖ := by
    intro s' t' hs' hst' hlt'
    have ht' : (0 : ℝ) ≤ t' := le_trans hs' hst'
    have h1 := dyadicPath_dist_limit hreach ha hb hab ht' k
    have h2 := dyadicPath_dist_limit hreach ha hb hab hs' k
    have h3 := dyadicPath_dist_same_level hreach ha hb hab k hs' hst' hlt'
    have hsplit : dyadicLimit hreach a b t' - dyadicLimit hreach a b s'
        = (dyadicLimit hreach a b t' - dyadicPath hreach a b k t')
          + ((dyadicPath hreach a b k t' - dyadicPath hreach a b k s')
            + (dyadicPath hreach a b k s' - dyadicLimit hreach a b s')) := by
      abel
    have hrev : ‖dyadicLimit hreach a b t' - dyadicPath hreach a b k t'‖
        = ‖dyadicPath hreach a b k t' - dyadicLimit hreach a b t'‖ := norm_sub_rev _ _
    calc ‖dyadicLimit hreach a b t' - dyadicLimit hreach a b s'‖
        ≤ ‖dyadicLimit hreach a b t' - dyadicPath hreach a b k t'‖
            + (‖dyadicPath hreach a b k t' - dyadicPath hreach a b k s'‖
              + ‖dyadicPath hreach a b k s' - dyadicLimit hreach a b s'‖) := by
          rw [hsplit]
          exact le_trans (norm_add_le _ _) (by gcongr; exact norm_add_le _ _)
      _ ≤ 7 * (3 / 4 : ℝ) ^ k * ‖b - a‖ := by rw [hrev]; linarith
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  rcases le_total s t with h | h
  · refine key s t hs h ?_
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ t - s)] at hst
    nlinarith [hst]
  · rw [norm_sub_rev]
    refine key t s ht h ?_
    rw [abs_of_nonpos (by linarith : t - s ≤ 0)] at hst
    nlinarith [hst]

/-- **The limit path is continuous.** -/
theorem continuousOn_dyadicLimit (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ / 2) :
    ContinuousOn (dyadicLimit hreach a b) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (3 / 4 : ℝ) ^ k < ε / (7 * (‖b - a‖ + 1)) :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨((2 : ℝ) ^ k)⁻¹, by positivity, ?_⟩
  intro s hs hds
  rw [dist_eq_norm]
  have hlt : |s - t| * 2 ^ k < 1 := by
    rw [Real.dist_eq] at hds
    have := mul_lt_mul_of_pos_right hds hpow
    rwa [inv_mul_cancel₀ (ne_of_gt hpow)] at this
  have hbd := dyadicLimit_dist_le hreach ha hb hab k ht.1 hs.1 hlt
  refine lt_of_le_of_lt hbd ?_
  rw [lt_div_iff₀ (by positivity)] at hk
  nlinarith [pow_pos (by norm_num : (0:ℝ) < 3 / 4) k, norm_nonneg (b - a)]

/-! ## The length of the limit path -/

/-- Every polygon sampled from a level-`k` dyadic polygon is shorter than the
arc: this is `Basin.Federer.sum_arcOf_dyadicSeq_le` read through a monotone
sample. -/
theorem sum_norm_dyadicSeq_comp_le (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ) (k : ℕ)
    {m : ℕ → ℕ} (hm : Monotone m) (n : ℕ) :
    ∑ i ∈ Finset.range n,
        ‖dyadicSeq hreach a b k (m (i + 1)) - dyadicSeq hreach a b k (m i)‖
      ≤ arcOf τ ‖b - a‖ := by
  have hτ : 0 < τ := hreach.1
  obtain ⟨hmem, hlen⟩ := dyadicSeq_spec hreach ha hb hab k
  have h1 := sum_norm_sub_comp_le (dyadicSeq hreach a b k) hm n
  have h2 : ∑ l ∈ Finset.Ico (m 0) (m n),
        ‖dyadicSeq hreach a b k (l + 1) - dyadicSeq hreach a b k l‖
      ≤ ∑ l ∈ Finset.range (m n),
        ‖dyadicSeq hreach a b k (l + 1) - dyadicSeq hreach a b k l‖ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro l hl
    simp only [Finset.mem_Ico, Finset.mem_range] at hl ⊢
    exact hl.2
  have h3 : ∑ l ∈ Finset.range (m n),
        ‖dyadicSeq hreach a b k (l + 1) - dyadicSeq hreach a b k l‖
      ≤ ∑ l ∈ Finset.range (m n),
        arcOf τ ‖dyadicSeq hreach a b k (l + 1) - dyadicSeq hreach a b k l‖ := by
    refine Finset.sum_le_sum fun l _ => ?_
    exact le_arcOf hτ (norm_nonneg _) (by linarith [hlen l])
  linarith [h1, h2, h3, sum_arcOf_dyadicSeq_le hreach ha hb hab k (m n)]

theorem sum_norm_dyadicPath_le (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ) (k n : ℕ)
    {u : ℕ → ℝ} (humono : Monotone u) :
    ∑ i ∈ Finset.range n,
        ‖dyadicPath hreach a b k (u (i + 1)) - dyadicPath hreach a b k (u i)‖
      ≤ arcOf τ ‖b - a‖ := by
  have hm : Monotone (fun i => ⌊u i * 2 ^ k⌋₊) := by
    intro i j hij
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right (humono hij) (by positivity))
  exact sum_norm_dyadicSeq_comp_le hreach ha hb hab k hm n

/-- **The limit path is shorter than the arc, on every sample.** -/
theorem sum_norm_dyadicLimit_le (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ / 2) (n : ℕ)
    {u : ℕ → ℝ} (humono : Monotone u) (hu0 : ∀ i, 0 ≤ u i) :
    ∑ i ∈ Finset.range n,
        ‖dyadicLimit hreach a b (u (i + 1)) - dyadicLimit hreach a b (u i)‖
      ≤ arcOf τ ‖b - a‖ := by
  have hτ : 0 < τ := hreach.1
  have habτ : ‖b - a‖ ≤ τ := by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ,
      (3 / 4 : ℝ) ^ k < ε / ((6 * (n : ℝ) + 1) * (‖b - a‖ + 1)) :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  have hpk : (0 : ℝ) < (3 / 4 : ℝ) ^ k := by positivity
  -- each term is within `6(3/4)^k‖b-a‖` of the level-`k` term
  have hstep : ∀ i : ℕ,
      ‖dyadicLimit hreach a b (u (i + 1)) - dyadicLimit hreach a b (u i)‖
        ≤ ‖dyadicPath hreach a b k (u (i + 1)) - dyadicPath hreach a b k (u i)‖
          + 6 * (3 / 4 : ℝ) ^ k * ‖b - a‖ := by
    intro i
    have h1 := dyadicPath_dist_limit hreach ha hb hab (hu0 (i + 1)) k
    have h2 := dyadicPath_dist_limit hreach ha hb hab (hu0 i) k
    have hsplit : dyadicLimit hreach a b (u (i + 1)) - dyadicLimit hreach a b (u i)
        = (dyadicLimit hreach a b (u (i + 1)) - dyadicPath hreach a b k (u (i + 1)))
          + ((dyadicPath hreach a b k (u (i + 1)) - dyadicPath hreach a b k (u i))
            + (dyadicPath hreach a b k (u i) - dyadicLimit hreach a b (u i))) := by
      abel
    have hrev : ‖dyadicLimit hreach a b (u (i + 1))
          - dyadicPath hreach a b k (u (i + 1))‖
        = ‖dyadicPath hreach a b k (u (i + 1))
          - dyadicLimit hreach a b (u (i + 1))‖ := norm_sub_rev _ _
    calc ‖dyadicLimit hreach a b (u (i + 1)) - dyadicLimit hreach a b (u i)‖
        ≤ ‖dyadicLimit hreach a b (u (i + 1)) - dyadicPath hreach a b k (u (i + 1))‖
            + (‖dyadicPath hreach a b k (u (i + 1)) - dyadicPath hreach a b k (u i)‖
              + ‖dyadicPath hreach a b k (u i) - dyadicLimit hreach a b (u i)‖) := by
          rw [hsplit]
          exact le_trans (norm_add_le _ _) (by gcongr; exact norm_add_le _ _)
      _ ≤ ‖dyadicPath hreach a b k (u (i + 1)) - dyadicPath hreach a b k (u i)‖
            + 6 * (3 / 4 : ℝ) ^ k * ‖b - a‖ := by rw [hrev]; linarith
  have hsum : ∑ i ∈ Finset.range n,
        ‖dyadicLimit hreach a b (u (i + 1)) - dyadicLimit hreach a b (u i)‖
      ≤ (∑ i ∈ Finset.range n,
          ‖dyadicPath hreach a b k (u (i + 1)) - dyadicPath hreach a b k (u i)‖)
        + (n : ℝ) * (6 * (3 / 4 : ℝ) ^ k * ‖b - a‖) := by
    calc ∑ i ∈ Finset.range n,
          ‖dyadicLimit hreach a b (u (i + 1)) - dyadicLimit hreach a b (u i)‖
        ≤ ∑ _i ∈ Finset.range n,
            (‖dyadicPath hreach a b k (u (_i + 1)) - dyadicPath hreach a b k (u _i)‖
              + 6 * (3 / 4 : ℝ) ^ k * ‖b - a‖) :=
          Finset.sum_le_sum fun i _ => hstep i
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpoly := sum_norm_dyadicPath_le hreach ha hb habτ k n humono
  have hslack : (n : ℝ) * (6 * (3 / 4 : ℝ) ^ k * ‖b - a‖) ≤ ε := by
    rw [lt_div_iff₀ (by positivity)] at hk
    nlinarith [Nat.cast_nonneg (α := ℝ) n, norm_nonneg (b - a), hpk]
  linarith [hsum, hpoly, hslack]

/-! ## The chord–arc theorem -/

/-- **Boissonnat–Lieutier–Wintraecken, Lemma 3.**

  `d_S(a,b) ≤ arcOf τ ‖b-a‖ = 2τ·arcsin(‖b-a‖/(2τ))`

for `a, b ∈ S` with `‖b-a‖ ≤ τ/2`, `d_S` the intrinsic distance of
`Basin/IntrinsicDist.lean`.  The witness is the limit of the dyadic refinements;
in particular `d_S(a,b) < ∞`, so `a` and `b` lie in the same connected component
of `S`, which is the step the paper's proof records before invoking
Lieutier–Wintraecken. -/
theorem intrinsicEDist_le_arcOf (hreach : HasReachAtLeast S τ) {a b : E d}
    (ha : a ∈ S) (hb : b ∈ S) (hab : ‖b - a‖ ≤ τ / 2) :
    intrinsicEDist S a b ≤ ENNReal.ofReal (arcOf τ ‖b - a‖) := by
  have habτ : ‖b - a‖ ≤ τ := by linarith [hreach.1]
  set γ : ℝ → E d := dyadicLimit hreach a b with hγ
  have hmem : eVariationOn γ (Set.Icc 0 1) ∈ pathLengthSet S a b :=
    ⟨γ, continuousOn_dyadicLimit hreach ha hb hab,
      fun t ht => dyadicLimit_mem hreach ha hb hab ht.1,
      dyadicLimit_zero hreach ha hb hab, dyadicLimit_one hreach ha hb hab, rfl⟩
  refine le_trans (sInf_le hmem) ?_
  rw [eVariationOn]
  refine iSup_le ?_
  rintro ⟨n, ⟨u, humono, hus⟩⟩
  have hu0 : ∀ i, 0 ≤ u i := fun i => (hus i).1
  have hreal := sum_norm_dyadicLimit_le hreach ha hb hab n humono hu0
  have hconv : ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
      = ENNReal.ofReal (∑ i ∈ Finset.range n, ‖γ (u (i + 1)) - γ (u i)‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
    exact Finset.sum_congr rfl fun i _ => by rw [edist_dist, dist_eq_norm]
  rw [hconv]
  exact ENNReal.ofReal_le_ofReal hreal

end Federer

end Basin

end
