# Vendored: Brouwer's fixed-point theorem

These five files are vendored from

    https://github.com/harfe/fixed-point-theorems-lean4   (MIT, see LICENSE)
    commit 770940ddf9878cf61952ed53d910b92bca841838, 28 July 2026

by the GitHub user `harfe`, and provide

    theorem brouwer_fixed_point {V : Type*}
        [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
        ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
        ∀ (f : C(s, s)), ∃ x, f x = x

proved from a cubical Sperner lemma (Kuhn 1960).  `sorry`-free; every
declaration reports only `propext`, `Classical.choice`, `Quot.sound`.

The local changes are listed below.

* Four `import FixedPointTheorems.X` lines were rewritten to
  `import Basin.Brouwer.X`: one in `apply_cubical_sperner.lean`, two in
  `brouwer.lean`, one in `cubical_sperner.lean`.  No declaration was renamed:
  the vendored names still live in the root namespace, exactly as upstream.
* The Lean and Mathlib v4.36 upgrade updates deprecated names and adapts the
  coordinate-count and boundary-face proofs to the current `Fin` and `Finset`
  APIs. File-local style settings retain the upstream proof layout.

The Lake project vendors these files to remain self-contained with Mathlib as
its only direct dependency. The Kakutani development is unused.

Needed for the sharp form of (R2): the local graph chart around `p ∈ S` requires
that `z ↦ P_T(π(p+z) − p)` be *onto* a neighbourhood, which follows from Brouwer
applied to `ψ(z) := z − φ(z) + w`.
