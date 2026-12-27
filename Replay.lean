import Lean
import Lean.Replay
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (m, _) ← readModuleData (← findOLean `Cycle)
  let base ← importModules m.imports {} 0
  let mut table := {}
  for c in m.constants do
    if let .axiomInfo _ := c then
      unless c.isUnsafe do throw (IO.userError s!"new axiom {c.name}")
    table := Std.HashMap.insert table c.name c
  let checked ← Environment.replay table base
  for name in [`SyntheticCycle.cycle_formula, `SyntheticCycle.cone_compare,
               `SyntheticCycle.Slot.attach, `SyntheticCycle.boundary,
               `SyntheticCycle.triangle_mixed] do
    unless checked.contains name do throw (IO.userError s!"missing {name}")
    IO.println s!"Kernel replay OK: {name}"
