import Basin
open Lean Elab Command

/-!
# The dependency check

Walks the environment from `Basin.basin_theorem` and reports which declarations
of the (R2) route the headline actually goes through.  The point is the paper's
proof route: the chord–arc theorem is stated for the *intrinsic distance*
`Basin.Federer.intrinsicEDist`, Lieutier–Wintraecken is applied to that, and
both must appear in the headline's dependency closure — not just the polygonal
invariant that a shortcut would consume.

Run with `lake env lean Rev.lean`; it fails loudly if a step of the route is
bypassed.
-/

def ourMod (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let m := env.header.moduleNames[idx.toNat]!
  if m == `Basin || (`Basin).isPrefixOf m then some m else none

partial def walk (env : Environment) : List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then walk env rest seen
    else
      let seen := seen.insert n
      if (ourMod env n).isNone then walk env rest seen
      else match env.find? n with
        | none => walk env rest seen
        | some ci =>
          let deps := ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with
            | some v => v.getUsedConstants | none => #[])
          walk env (deps.toList ++ rest) seen

/-- The (R2) route, in the order the paper prints it: the intrinsic distance,
Boissonnat–Lieutier–Wintraecken's chord–arc bound for it and the limit path that
proves it, Lieutier–Wintraecken's intrinsic tangent-variation theorem and the
chaining it runs on, and the two composites. -/
def route : List Name :=
  [`Basin.Federer.dyadicSeq, `Basin.Federer.sum_arcOf_dyadicSeq_le,
   `Basin.Federer.dyadicLimit, `Basin.Federer.intrinsicEDist,
   `Basin.Federer.intrinsicEDist_le_arcOf,
   `Basin.Federer.exists_path_of_intrinsicEDist_lt,
   `Basin.angLe_of_seq, `Basin.angLe_of_path, `Basin.angLe_intrinsic,
   `Basin.angLe_le_two_arcsin, `Basin.norm_tang_sub_le_sharp]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for src in [`Basin.basin_theorem, `Basin.norm_tang_sub_le_sharp,
              `Basin.angLe_le_two_arcsin, `Basin.angLe_intrinsic,
              `Basin.Federer.intrinsicEDist_le_arcOf] do
    let seen := walk env [src] {}
    IO.println s!"FROM {src}:"
    for t in route do
      if t != src then
        let tag := if seen.contains t then "USES" else "no  "
        IO.println s!"    {tag}  {t}"
  -- reverse dependencies inside our modules
  IO.println "\nUSERS (our modules) of each step:"
  for t in route do
    let mut users : Array Name := #[]
    for (n, ci) in env.constants.toList do
      if (ourMod env n).isSome && !n.isInternalDetail then
        let deps := ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with
          | some v => v.getUsedConstants | none => #[])
        if deps.contains t && n != t then users := users.push n
    IO.println s!"  {t}  <-  {users.size} : {users.toList.take 6}"
  -- the headline must go through every step
  let seen := walk env [`Basin.basin_theorem] {}
  let missing := route.filter fun t => !seen.contains t
  if missing.isEmpty then
    IO.println "\nOK  Basin.basin_theorem goes through the whole (R2) route,\
      \n    intrinsic distance and both cited theorems included."
  else
    throwError "Basin.basin_theorem bypasses {missing}"
