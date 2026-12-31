import Cost.DomainSingleton

/-! The two holes split at their longest common prefix. Stems may
be empty, including the access stem. -/
namespace Index.Domain.Encoding
open Factor
open Cost.Prefix.Deactivate (Generator)
variable {l k : Nat}

structure Fixed (l : Nat) where
  size : Nat
  gen : Generator l size
def Fixed.tree (S : Fixed l) := S.gen.tree

structure Layer (l : Nat) where
  label : Fin l
  dir : Bool
  side : Fixed l

def Layer.fill (L : Layer l) (t : InputTree l) : InputTree l :=
  if L.dir then graft L.label L.side.tree t else graft L.label t L.side.tree

abbrev Stem (l : Nat) := List (Layer l)
def fill (s : Stem l) (t : InputTree l) := s.foldr Layer.fill t

structure Frame (l : Nat) where
  stem : Stem l
  label : Fin l
  swap : Bool
  arm : Bool → Stem l

def Frame.plug (F : Frame l) (t : Bool → InputTree l) :=
  fill F.stem (graft F.label (fill (F.arm false) (t (false != F.swap)))
    (fill (F.arm true) (t (true != F.swap))))

structure Map (k l : Nat) where
  access : Stem l
  frame : Fin k → Frame l
  stop : Option (Fin k × Fixed l)

def Map.Padded (M : Map k l) (s : InputTree k) :=
  ∀ z t, M.stop = some (z,t) → ∀ u d, s u = z → s (u++[d]) = z

def Map.out (M : Map k l) (a : Fin k) (t : Bool → InputTree l) :=
  match M.stop with
  | none => (M.frame a).plug t
  | some (z,f) => if a = z then f.tree else (M.frame a).plug t

def Map.Expands (M : Map k l) (s : InputTree k) (t : InputTree l) :=
  M.Padded s ∧ ∃ g : Addr → InputTree l, t = fill M.access (g []) ∧
    ∀ u, g u = M.out (s u) (fun d => g (u++[d]))

end Index.Domain.Encoding
