import Index.Pair.Solve
import Index.Guide.Build
import Index.Guide.Observer
import Index.Guide.Spoil

namespace Index

/-- Guidable presentation of the complement of an arbitrary finite
nondeterministic max-even automaton on ordered binary trees. -/
def guidableComplement : Complement :=
  Guide.complement Guide.determinizer (Guide.spoilers (fun G m h => G.solved _ m h))

end Index
