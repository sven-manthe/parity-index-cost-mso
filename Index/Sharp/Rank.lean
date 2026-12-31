import Index.Sharp.Spec

namespace Index.Sharp
variable {X : Type}

namespace Alg
variable (A : Alg X)

instance : DecidableEq A.M := A.eq

def unique {Y : Type} [DecidableEq Y] : List Y → List Y
  | [] => []
  | a :: l => if a ∈ l then unique l else a :: unique l

def ideal (x : A.M) := unique (A.elts.elems.map (fun y => A.mul y x))
def rank (x : A.M) := (A.ideal x).length

end Alg
end Index.Sharp
