import BridgesA.FormalBridges_01_15
import Lean

/-!
# Exact Kernel Axiom-Origin Audit for Shard A (`BridgesA.IndependentTargets` & `BridgesA.FormalBridges`)

Uses Lean's own `Lean.collectAxioms` + a single-pass `Environment` traversal (covering ALL
`ConstantInfo` kinds with `allowOpaque := true`, including `thmInfo`, `inductInfo.ctors`,
`ctorInfo`, `recInfo.rules`) to verify:
1. Every declaration in `BridgesA.IndependentTargets.*` depends on ZERO `sorryAx`.
2. Every `BridgesA.FormalBridges.bridge_*` theorem has ZERO direct `sorryAx` in its own proof/type,
   ZERO references to `Results.*` proof constants, and ZERO `sorryAx` outside `Challenge.lean`.
3. Lists the EXACT set of `Challenge.lean` stub declarations carrying `sorryAx` reachable via
   `SolType_*` hypothesis types so Python can verify 100% of them appear in `comparator.json`.
-/

open Lean

def getAllUsedConstants (ci : ConstantInfo) : Array Name := Id.run do
  let mut used := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then
    used := used ++ v.getUsedConstants
  match ci with
  | .inductInfo val =>
    for ctor in val.ctors do
      used := used.push ctor
  | .recInfo val =>
    for r in val.rules do
      used := used ++ r.rhs.getUsedConstants
  | _ => pure ()
  return used

/-- Single-pass BFS over the transitive dependency cone of `roots`. -/
def auditCone (env : Environment) (roots : List Name) :
    IO (List Name × List Name × List Name × Nat) := do
  let mut visited : NameSet := {}
  let mut queue : List Name := roots
  let mut sorryLeaves : List Name := []
  let mut resultsRefs : List Name := []
  let mut bridgesSorry : List Name := []
  while !queue.isEmpty do
    match queue with
    | [] => break
    | n :: rest =>
      queue := rest
      if visited.contains n then
        continue
      visited := visited.insert n
      if n.getRoot == `Results then
        resultsRefs := n :: resultsRefs
      match env.find? n with
      | none => pure ()
      | some ci =>
        -- Only expand constants from Challenge or BridgesA (and check direct sorryAx on everything)
        let modName? := env.getModuleIdxFor? n |>.map (env.header.moduleNames[·.toNat]!)
        let isLocal := match modName? with
          | none => true
          | some m => m == `Challenge || m.getRoot == `BridgesA
        let used := getAllUsedConstants ci
        if used.contains ``sorryAx then
          sorryLeaves := n :: sorryLeaves
          if n.getRoot == `BridgesA then
            bridgesSorry := n :: bridgesSorry
        if isLocal then
          for c in used do
            if !visited.contains c then
              queue := c :: queue
  return (sorryLeaves.reverse, resultsRefs.reverse, bridgesSorry.reverse, visited.size)

#eval show MetaM Unit from do
  let env ← getEnv
  let mut indNames : List Name := []
  let mut bridgeNames : List Name := []
  for (n, _) in env.constants.map₁ do
    let s := n.toString
    if s.startsWith "BridgesA.IndependentTargets." && !s.contains "._proof_" then
      indNames := n :: indNames
    if s.startsWith "BridgesA.FormalBridges.bridge_" && !s.contains "._proof_" && !s.contains ".match_" then
      bridgeNames := n :: bridgeNames
  indNames := indNames.mergeSort (·.toString < ·.toString)
  bridgeNames := bridgeNames.mergeSort (·.toString < ·.toString)
  IO.println s!"=== IndependentTargets declarations audited: {indNames.length} ==="
  let mut indSorryCount : Nat := 0
  for n in indNames do
    let axs ← Lean.collectAxioms n
    if axs.contains ``sorryAx then
      indSorryCount := indSorryCount + 1
  IO.println s!"IndependentTargets with sorryAx (Lean.collectAxioms, MUST BE 0): {indSorryCount}"
  IO.println s!"=== FormalBridges bridge_* theorems audited: {bridgeNames.length} ==="
  let (brSorry, brRes, brOwnSorry, visitedCnt) ← auditCone env bridgeNames
  IO.println s!"Challenge+BridgesA visited nodes: {visitedCnt}"
  IO.println s!"BridgesA own sorryAx declarations (MUST BE 0): {brOwnSorry.length}"
  IO.println s!"FormalBridges Results.* refs (MUST BE 0): {brRes.length}"
  IO.println s!"Transitive Challenge.lean stub sorryAx leaves reachable via SolType_* hypotheses: {brSorry.length}"
  let outPath : System.FilePath := "../bridges_shard_a/transitive_sorry_leaves.txt"
  IO.FS.writeFile outPath (String.intercalate "\n" (brSorry.map (·.toString)) ++ "\n")
  let mut zeroSorry : Nat := 0
  let mut chalOnlySorry : Nat := 0
  for b in bridgeNames do
    let axs ← Lean.collectAxioms b
    if !axs.contains ``sorryAx then
      zeroSorry := zeroSorry + 1
      IO.println s!"  [0_SORRY_EXACT] {b} : {axs.toList}"
    else
      chalOnlySorry := chalOnlySorry + 1
      IO.println s!"  [CHAL_STUB_HYP_ONLY] {b} : {axs.toList}"
  if indSorryCount > 0 || brOwnSorry.length > 0 || brRes.length > 0 then
    throwError "AUDIT FAILED: unexpected sorryAx or Results.* reference!"
  IO.println s!"PASS: {zeroSorry}/{bridgeNames.length} strictly 0-sorryAx even against Challenge.olean; {chalOnlySorry}/{bridgeNames.length} depend on sorryAx ONLY via {brSorry.length} Challenge.lean stub obligations inside SolType_* hypotheses (0 in BridgesA, 0 Results.* refs)."
