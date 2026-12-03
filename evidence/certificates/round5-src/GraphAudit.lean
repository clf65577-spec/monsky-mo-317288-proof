import Solution
import Lean.Util.FoldConsts

-- Independent reporting command; never included in the proof.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut todo := [`OMA.solution]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "unknown constant {n}"
    for k in ci.getUsedConstantsAsSet.toList do
      let s := k.toString
      if s.contains "Monsky" || s.contains "mo_317288" then
        IO.println s!"{n}\t{k}"
        todo := k :: todo
