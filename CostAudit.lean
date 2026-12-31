import Cost
import Lean.Compiler.IR.EmitUtil
import Lean.Elab.Command

/-! Inspect the compiler IR for closed operations on finite data. This
diagnostic is separate from the kernel proofs. The reference set below
uses the primitive names of the pinned Lean toolchain. -/
open Lean IR

run_cmd do
  let env ← getEnv
  let allowed := [`Array.mk, `Array.emptyWithCapacity, `getObjTagNat, `Array.mkEmpty, `Array.push,
    `Array.size, `Array.getInternalBorrowed, `Array.ugetBorrowed, `Array.toList, `Thunk.mk, `Thunk.get,
    `Nat.add, `Nat.sub, `Nat.mul, `Nat.div, `Nat.mod, `Nat.pow, `Nat.shiftRight, `USize.sub, `USize.ofNat, `USize.decEq,
    `Nat.decEq, `Nat.decLt, `Nat.decLe]
  let mut todo := [``Cost.Sep.separationSentence, ``Cost.Sep.separate,
    ``Index.Domain.tests, ``Index.Domain.synthesize, ``Index.Domain.witness,
    ``Index.Domain.tableTest, ``Index.Domain.tableCompile, ``Index.Domain.obstructionAut,
    ``Index.Table.domainTest, ``Index.Table.domainSolve, ``Index.Domain.Encoding.preimage,
    ``Index.Domain.widthBound, ``Index.Domain.Encoding.image,
    ``Index.Domain.Encoding.WordCode.Code.image, ``Index.Domain.Encoding.WordCode.Code.inverse,
    ``Cost.Prefix.limitedB, ``Cost.Prefix.universalB, ``Cost.Prefix.imageSearch,
    ``Cost.Reverse.sFormula, ``Cost.Reverse.bFormula, ``Cost.Computation.shorten,
    ``Cost.Computation.openCode, ``Cost.Computation.projectionFormula,
    ``Cost.AlternatingS.dual, ``Cost.AlternatingS.embed, ``Cost.AlternatingS.pooled,
    ``Cost.AlternatingB.convert,
    ``Cost.Generic.sentence, ``Cost.Syntax.Blocks.check,
    ``Cost.Syntax.Parse.test, ``Cost.Syntax.Parse.testBoth, ``Cost.Syntax.Formula.fixed,
    ``Cost.Computation.code, ``Cost.Computation.instanceCode,
    ``Cost.Computation.Safety.sentence, ``Cost.Projection.DomainCode.decode]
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
