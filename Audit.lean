import Index.Witnesses
import Index.Minimal
import Lean.Compiler.IR.EmitUtil
import Lean.Elab.Command

/-! Inspect the compiler IR for closed operations on finite data. This
diagnostic is separate from the kernel proofs. The reference set below
uses the primitive names of the pinned Lean toolchain. -/
open Lean IR

run_cmd do
  let env ← getEnv
  if usesModuleFrom env `Index.Least || usesModuleFrom env `Index.Synthesis then
    throwError "Unexpected import of the alternative cap search"
  let allowed := [`getObjTagNat, `Array.emptyWithCapacity, `Array.mkEmpty, `Array.push,
    `Array.size, `Array.getInternalBorrowed, `Array.toList, `Thunk.mk, `Thunk.get,
    `Nat.add, `Nat.sub, `Nat.mul, `Nat.div, `Nat.mod, `Nat.pow, `Nat.shiftRight,
    `Nat.decEq, `Nat.decLt, `Nat.decLe]
  let mut todo := [``Index.Table.refutations, ``Index.Table.minimalIndices, ``Index.Table.minimalAutomata,
    ``Index.Table.indexTest, ``Index.Table.separationTest,
    ``Index.Table.reindex, ``Index.Table.separate, ``Index.Table.reindexSize,
    ``Index.Table.separatorSize]
  let mut seen : NameSet := {}
  let mut foreign : NameSet := {}
  -- A traversal limit is a check failure. It does not bound the algorithm.
  for _ in [:100000] do
    let decl :: rest := todo | break
    todo := rest
    if seen.contains decl then continue
    seen := seen.insert decl
    if (`Classical).isPrefixOf decl then throwError "Classical runtime reference {decl}"
    let some d := findEnvDecl env decl | throwError "No IR for {decl}"
    if let .extern .. := d then
      unless allowed.contains decl do throwError "Unexpected primitive {decl}"
      foreign := foreign.insert decl
    todo := (collectUsedDecls env [d]).toList ++ todo
  unless todo.isEmpty do throwError "Incomplete traversal"
  logInfo m!"Reachable declarations {seen.toList.length}, external primitives {foreign.toList}"
