import Lean

/-! A diagnostic run separately from the proof. Check all project theorems,
including private auxiliary lemmas, for unapproved axioms. -/
open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `Zhu75
  Lean.withImportModules #[{module := root}] {} fun env => do
    let names := env.header.moduleNames
    let mut todo : Array Name := #[]
    let mut thms := 0
    let mut count := 0
    let mut ax := 0
    for (n, ci) in env.constants.map₁ do
      let some i := env.getModuleIdxFor? n | continue
      if !root.isPrefixOf names[i.toNat]! then continue
      count := count + 1
      if ci.isAxiom then ax := ax + 1
      if let .thmInfo _ := ci then
        if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"non-replayable theorem {n}")
        thms := thms + 1
      if !ci.isUnsafe && !ci.isPartial then todo := todo.push n
    if thms == 0 || ax != 0 then throw (IO.userError s!"unexpected counts {thms}, {ax}")
    IO.println s!"Project modules {(names.filter (root.isPrefixOf ·)).size}"
    IO.println s!"Project constants {count}"
    IO.println s!"Project theorem declarations {thms}"
    IO.println s!"Project axioms {ax}"
    IO.println s!"Project replay roots {todo.size}"
    let mut seen : NameSet := {}
    let mut axioms : NameSet := {}
    while let some n := todo.back? do
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.constants.find? n | throw (IO.userError s!"missing constant {n}")
      if ci.isAxiom then axioms := axioms.insert n
      for k in ci.getUsedConstantsAsSet do
        if !seen.contains k then todo := todo.push k
    IO.println s!"Reachable constants {seen.size}"
    for a in axioms do
      IO.println s!"Used axiom {a}"
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throw (IO.userError s!"unexpected axiom {a}")
