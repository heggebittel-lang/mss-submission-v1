import Lean.Replay

/-! Recheck local declarations from their .olean files. The starting
environment contains external imports only. The caller supplies the
entire local import closure, including the bridge's two parent projects. -/
open Lean

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "Expected module names"
  let names := args.map String.toName
  let mut deps : Array Import := #[]
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut thms : Array Name := #[]
  let mut repeats : Array Name := #[]
  let mut skip := 0
  let mut copies := 0
  let mut variants : Array (Name × ConstantInfo) := #[]
  for m in names do
    let file ← findOLean m
    if ← (OLeanLevel.server.adjustFileName file).pathExists then
      throw <| IO.userError s!"Expected a single Lean object part for {m}"
    let (data, _) ← readModuleData file
    for dep in data.imports do
      unless names.contains dep.module || deps.any (·.module == dep.module) do
        deps := deps.push dep
    for x in data.constNames, info in data.constants do
      if x != info.name then throw <| IO.userError s!"Name mismatch: {m} / {x}"
      if let .axiomInfo _ := info then throw <| IO.userError s!"Local axiom: {x}"
      if info.isUnsafe || info.isPartial then skip := skip + 1
      if let .thmInfo _ := info then
        if info.isUnsafe || info.isPartial then throw <| IO.userError s!"Skipped theorem: {x}"
        thms := thms.push x
      if let some prev := declarations[x]? then
        match prev, info with
        | .thmInfo a, .thmInfo b =>
          unless a.type == b.type && a.levelParams == b.levelParams && a.all == b.all do
            throw <| IO.userError s!"Different theorem headers for {x} in {m}"
          if a.value != b.value then
            variants := variants.push (x,info)
          repeats := repeats.push x
          copies := copies + 1
        | _, _ => throw <| IO.userError s!"Repeated non-theorem {x} in {m}"
      else
        declarations := declarations.insert x info
  IO.println s!"Loaded {names.length} local modules. Direct external imports: {deps.size}."
  let base ← importModules deps {} 0
  for m in base.header.modules do
    if names.contains m.module then throw <| IO.userError s!"Already imported {m.module}"
  for x in thms do
    if (base.toKernelEnv.find? x).isSome then throw <| IO.userError s!"External theorem collision: {x}"
  let verify (inputs : Std.HashMap Name ConstantInfo) : IO Unit := do
    let checked ← base.replay inputs
    for x in thms do
      let some (.thmInfo c) := checked.toKernelEnv.find? x
        | throw <| IO.userError s!"Missing replayed theorem: {x}"
      let some (.thmInfo i) := inputs[x]? | throw <| IO.userError s!"Missing input: {x}"
      unless c.type == i.type && c.value == i.value && c.levelParams == i.levelParams do
        throw <| IO.userError s!"Theorem changed during replay: {x}"
  verify declarations
  -- Separate files can generate the same equation theorem with different proofs.
  -- Replay each alternate body under its original name in a new kernel environment.
  for (x,ci) in variants do
    IO.println s!"Rechecking an alternate proof of {x}."
    verify (declarations.insert x ci)
  if thms.isEmpty then throw <| IO.userError "No theorems were checked"
  for x in repeats do IO.println s!"Repeated theorem name: {x}"
  IO.println s!"Lean kernel replay passed. Distinct theorem names: {thms.size - copies}. Occurrences: {thms.size}. Repeats: {copies}. Alternate proofs checked: {variants.size}."
  IO.println s!"Unsafe or partial auxiliary declarations excluded by Lean.Replay: {skip}. No theorem excluded."
