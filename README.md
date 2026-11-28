# An Explicit Basin for Nesterov Acceleration under Local PL — Lean 4

Lean 4 formalization of Theorem 1 of *An Explicit Basin for Nesterov Acceleration under Local PL
near a Manifold of Minimizers* (OPT 2026).

## The statement

[Challenge.lean](Challenge.lean) states the theorem `local_acceleration` using only Mathlib
definitions; it is Listing 1 of the paper. [Solution.lean](Solution.lean) proves it with the
library in [Basin/](Basin/). To trust the result, it suffices to read `Challenge.lean`.

## Checking the proof

Install [elan](https://github.com/leanprover/elan); Lean and Mathlib are pinned to v4.36.0.
From the repository root:

```bash
lake exe cache get
lake comparator
```

`lake comparator` builds both files in a sandbox (Linux with `bubblewrap`) and checks that
`Solution.lean` proves exactly the statement of `Challenge.lean`, that Lean's kernel accepts the
proof, and that it uses no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
([comparator.json](comparator.json)). A successful run ends with `Your solution is okay!`.
`lake comparator --paranoid` also replays the proof through five further kernels. Without
`bubblewrap`, for example on macOS, `lake comparator --inadvisably-no-sandbox` runs the same
checks unsandboxed; Lake then warns that the run is not trustworthy.

## Contents

- `Basin/`: the proof, about 19 000 lines. `Basin.basin_theorem` in `Basin/FromReach.lean` is
  Theorem 1 in the paper's notation.
- `Basin/Examples.lean`: the unit-circle example of Section 3 of the paper.
- `Basin/Brouwer/`: Brouwer's fixed-point theorem, vendored from
  [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4).
- `Rev.lean`: checks that the proof of (R2) goes through both cited theorems
  (`lake build && lake env lean Rev.lean`).

## License

Apache-2.0, except `Basin/Brouwer/` (MIT, see `Basin/Brouwer/LICENSE`).
