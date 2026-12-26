import Lean.Replay
import Lean.Util.Path

/-! Recheck this project's declarations in a fresh Lean environment
containing the dependency modules only. Run after building Graver. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let loaded ← importModules #[{ module := `Graver }] {}
  let mut base := #[]
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  for m in loaded.header.moduleNames, d in loaded.header.moduleData do
    if (`Graver).isPrefixOf m then
      modules := modules + 1
      for c in d.constants do
        project := project.insert c.name c
    else
      base := base.push ({ module := m } : Import)
  let deps ← importModules base {}
  for n in [`Graver.graver, `Graver.theorem_2_1] do
    if (deps.find? n).isSome || !project.contains n then
      throw <| IO.userError s!"Cannot isolate {n}"
  -- Reset module-local name bookkeeping after every replay. Private
  -- equational lemmas in different modules may share a display name.
  let mut checked := deps
  let mut count := 0
  let mut skipped := 0
  for m in loaded.header.moduleNames, d in loaded.header.moduleData do
    if (`Graver).isPrefixOf m then
      let mut fresh : Std.HashMap Name ConstantInfo := {}
      for c in d.constants do
        if (checked.toKernelEnv.find? c.name).isNone then
          if c.isUnsafe || c.isPartial then
            skipped := skipped + 1
          else
            if let .axiomInfo _ := c then throw <| IO.userError s!"Project axiom {c.name}"
            fresh := fresh.insert c.name c
      count := count + fresh.size
      let next ← checked.replay fresh
      checked := Environment.ofKernelEnv next.toKernelEnv
  IO.println s!"Replayed {count} declarations from {modules} project modules. Skipped {skipped} unsafe or partial declarations."
  for n in [`Graver.graver, `Graver.theorem_2_1] do
    unless (checked.toKernelEnv.find? n).isSome do throw <| IO.userError s!"Replay missing {n}"
  IO.println "Kernel replay passed for both main theorems."

