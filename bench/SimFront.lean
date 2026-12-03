import Ski.SimFront
import Ski.Front0Text
open Term Front SimGroup

/-!
The hypotheses of `SimGroup.simulation_groups` for a source file, decided
as compiled code.

`simfront` checks the self-hosted front end's source as `Ski/Front0Text.lean`
holds it; `simfront FILE` checks FILE (ASCII lexicon).  It prints the number
of names of the program as written and as compiled, the sizes of the groups
of mutually recursive equations, and the two checks `desugarsFile` and
`fixedFile`, which `SimGroup.file_hypotheses` turns into `Desugars` and
`Fixed`.  It exits 1 unless both are `true`.

This runs the Lean functions as native code.  It is evidence that the two
checks return `true`, not a kernel proof.
-/

def main (args : List String) : IO UInt32 := do
  let src ← match args with
    | [] => pure front0Text
    | [file] => pure ((← IO.FS.readFile file).toList.map Char.toNat)
    | _ => do IO.eprintln "usage: simfront [FILE]"; return 2
  let p := progG src
  IO.println s!"names as written {p.1.length}, as compiled {p.2.1.length}"
  IO.println s!"groups {p.2.2.map fun G => G.n}"
  let d := desugarsFile src
  let f := fixedFile src
  IO.println s!"desugarsFile {d}"
  IO.println s!"fixedFile {f}"
  return if d && f then 0 else 1
