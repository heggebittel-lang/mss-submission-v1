import MSSIncidenceLink
import MSSOpenLink
import Lean.Util.CollectAxioms

/-! Check every theorem declaration in the imported local modules, including
private and generated theorems. The Python verifier also checks module coverage. -/
open Lean

/-! Core definitions and fully explicit statement types. -/
run_cmd logInfo "BEGIN DEFINITIONS"
#print MSS.Link.sign
#print MSS.Link.Tracks
#print MSS.Link.points
#print MSS.Link.Exact
#print MSS.Link.Chart
#print MSS.Link.recorded
#print MSS.Link.Pinned
#print MSS.Link.Independent
#print MSS.Link.FixedGridTest
#print MSS.Link.Arcs
#print MSS.Link.Orders
#print MSS.Link.FreeOrders
#print MSS.Link.AllPairs
#print MSS.Link.Projected
#print MSS.Link.costs
#print MSS.Link.openQuestions
#print MSS.Link.discrepancies
#print MSS.Link.freeCosts
#print MSS.Link.tied
#print MSS.Link.merged
#print MSS.Link.Balanced
#print MSS.Link.LinearFit
#print MSS.Link.Numbering.Raw
#print MSS.Link.Numbering.Family

run_cmd logInfo "BEGIN EXPLICIT TYPES"
set_option pp.explicit true in
set_option pp.proofs true in
set_option pp.universes true in
set_option pp.fullNames true in
set_option pp.maxSteps 1000000 in
run_cmd do
  let env ← getEnv
  for x in [``MSS.Link.records,
            ``MSS.Link.rawMatrix,
            ``MSS.Link.fixedGrids,
            ``MSS.Link.commonGrids,
            ``MSS.Link.independentGrids,
            ``MSS.Link.theorem2,
            ``MSS.Link.minimum,
            ``MSS.Link.empty,
            ``MSS.Link.openMinimum,
            ``MSS.Link.universalBox,
            ``MSS.Link.openSharp,
            ``MSS.Link.openEmpty,
            ``MSS.Link.fixedLower,
            ``MSS.Link.commonLower,
            ``MSS.Link.threeRaw,
            ``MSS.Link.sharpDiscrepancy,
            ``MSS.Link.independentOne,
            ``MSS.Link.independentSix,
            ``MSS.Link.cycleTest,
            ``MSS.Link.Numbering.classified,
            ``MSS.Link.Numbering.familyCount] do
    let some info := env.find? x | throwError "Missing declaration {x}"
    logInfo m!"Signature {x}\n{info.type}"
run_cmd logInfo "END EXPLICIT TYPES"

set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut groups : Nat := 0
  for m in env.header.modules, d in env.header.moduleData do
    let key := m.module.toString
    if ["MSSAnswerLink", "MSSArcLink", "MSSBehaviorLink", "MSSCycleLink", "MSSEdgeLink", "MSSIncidenceLink", "MSSLinkedResults", "MSSNumberLink", "MSSOpenLink", "MSSPolicyLink", "MSSSignLink"].contains key then
      let mut count : Nat := 0
      for x in d.constNames, info in d.constants do
        if let .axiomInfo _ := info then
          throwError "New axiom in {key}: {x}"
        if let .thmInfo _ := info then
          let ax ← collectAxioms x
          for a in ax do
            unless a == `propext || a == `Classical.choice || a == `Quot.sound do
              throwError "Unexpected axiom {a} in {x}"
          count := count+1
      logInfo m!"Module {key} checked {count} theorem constants"
      groups := groups+1
      total := total+count
  if total == 0 then throwError "No local theorems found"
  logInfo m!"Axiom scan passed for {total} theorem constants in {groups} modules"
