import ReviewProof
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

open Lean Elab Command

namespace IndependentMonskyReview

def upstreamName : Name := `OMA.S_mo_317288.main

def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

def inspect (root : Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let rootInfo ← getConstInfo root
  let some rootBody := rootInfo.value? (allowOpaque := true)
    | throwError "No proof body available for {root}"
  let mut pending := rootBody.getUsedConstants.toList
  let firstLayer := pending.length
  let mut seen : NameSet := {}
  let mut axiomNames : List Name := []
  let mut missingTheoremBodies : List Name := []
  let mut checked : Nat := 0
  while !pending.isEmpty do
    let current :: rest := pending | break
    pending := rest
    if seen.contains current then continue
    if current == upstreamName then
      throwError "Upstream statement used as a proof dependency in {root}"
    seen := seen.insert current
    checked := checked + 1
    let some info := env.find? current | throwError "Missing declaration {current}"
    if info.isUnsafe then throwError "Unsafe dependency {current}"
    if let .axiomInfo _ := info then
      unless allowedAxioms.contains current do throwError "Unexpected axiom {current}"
      axiomNames := current :: axiomNames
    if let .thmInfo _ := info then
      if (info.value? (allowOpaque := true)).isNone then
        missingTheoremBodies := current :: missingTheoremBodies
    pending := info.getUsedConstantsAsSet.toList ++ pending
  let audited ← collectAxioms root
  unless audited.all (allowedAxioms.contains ·) do
    throwError "Kernel axiom audit found extra dependencies in {root}"
  logInfo m!"{root}: {firstLayer} direct body constants, {checked} transitive constants"
  logInfo m!"Direct traversal axioms: {axiomNames}; Lean axiom collector: {audited}"
  logInfo m!"Unavailable theorem bodies: {missingTheoremBodies.length}"
  unless missingTheoremBodies.isEmpty do
    logInfo m!"First unavailable declarations: {missingTheoremBodies.take 8}"

end IndependentMonskyReview

example : type_of% @_root_.OMA.S_mo_317288.main := @_root_.OMA.solution

run_cmd do
  let env ← getEnv
  let proofInfo ← getConstInfo `OMA.solution
  let targetInfo ← getConstInfo `OMA.S_mo_317288.main
  unless proofInfo.type == targetInfo.type do
    throwError "Stored theorem type differs from the official declaration type"
  let some targetModule := env.getModuleIdxFor? `OMA.S_mo_317288.main
    | throwError "Expected the target to be imported"
  let some proofModule := env.getModuleIdxFor? `OMA.solution
    | throwError "Expected the solution to be imported"
  unless env.header.moduleNames[targetModule.toNat]? == some `OMAStatements.S_mo_317288 do
    throwError "Unexpected source module for the target"
  unless env.header.moduleNames[proofModule.toNat]? == some `ReviewProof do
    throwError "Unexpected source module for the solution"
  logInfo "The stored solution and target types are structurally identical"
  for root in [`OMA.solution, `Monsky.Assembly.h1, `Monsky.Assembly.h2,
      `Monsky.Assembly.pairNext, `Monsky.Assembly.correction_values] do
    IndependentMonskyReview.inspect root

#print axioms OMA.solution
#print axioms Monsky.Assembly.h1
#print axioms Monsky.Assembly.h2
#print axioms OMA.S_mo_317288.main
