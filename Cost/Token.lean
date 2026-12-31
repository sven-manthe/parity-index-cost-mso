/-! Instruction symbols for prefix codes of cost formulas. -/
namespace Cost.Computation

inductive Op where
  | bot | root | singleton | subset | child (d : Bool) | size
  | neg | disj | conj | ex | all | plain
deriving DecidableEq

end Cost.Computation
