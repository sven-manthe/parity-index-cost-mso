import Index.Limit.Ordered
import Index.Limit.Extract
import Index.Limit.Regular

/-! Effective generation of regular witnesses with bounded pathwidth
and directed cycle rank. One numbered control is used at every cap. -/
namespace Index.Limit
open Factor

abbrev Vert (C b k : Nat) := Fin C × (Fin b → Fin (k+1))

structure Generator (l C b k : Nat) where
  root : Vert C b k
  step : Vert C b k → Bool → Vert C b k
  label : Vert C b k → Fin l
  shape : ∀ x d, Graph.Step x.2 (step x d).2

namespace Generator
variable {l C b k : Nat} (G : Generator l C b k)

def tree (a : Addr) := G.label (a.foldl G.step G.root)
def edge (x y : Vert C b k) := ∃ d, G.step x d = y

def vertices (C b k : Nat) : Listing (Vert C b k) :=
  (Listing.fin C).prod (.arr b (.fin (k+1)))

theorem size (C b k : Nat) : (vertices C b k).elems.length = C * (k+1)^b := by
  simp only [vertices,Listing.prod_len,Listing.arr_len,Listing.fin_len]

theorem bounds :
    Graph.PathBags G.edge ((2*b+1)*C) ∧ Graph.CycleRankLE G.edge ((b+1)*C) :=
  Graph.bounds (Nat.zero_lt_succ k) _ Prod.fst Prod.snd
    (fun _ _ => Prod.ext) (by rintro x _ ⟨d,rfl⟩; exact G.shape x d)

end Generator

namespace Task.Ordered
variable {l : Nat} {F : Task} {x : F.V} (H : F.arena.Eve (F.beginAt x)) [DecidableEq H.S]

def controls := H.states.prod (Listing.arr F.ns (.fin F.ns))
abbrev number := (controls H).elems.length

variable (k : Nat)

def encode (z : Cell H k) : Vert (number H) F.ns k :=
  letI := Listing.decFunc (Y := Fin F.ns) (.fin F.ns)
  ((controls H).code (z.1,z.2.1),z.2.2)

def decode (v : Vert (number H) F.ns k) : Cell H k :=
  let y := (controls H).read v.1
  (y.1,y.2,v.2)

theorem inverse (z : Cell H k) : decode H k (encode H k z) = z := by
  simp only [decode,encode,Listing.read_code]

def build (out : F.U → Fin l) : Generator l (number H) F.ns k where
  root := encode H k (root H k)
  step v d := encode H k (next H k (decode H k v) d)
  label v := out (H.play (decode H k v).1)
  shape v d := Digits.graph (decode H k v).2 (ops H k (decode H k v) d)

theorem unfold_build (out : F.U → Fin l) :
    (build H k out).tree = fun a => out (H.play (atNode H k a).1) := by
  have run (a : Addr) : decode H k (a.foldl (build H k out).step (build H k out).root) =
      atNode H k a := by
    induction a using Labeling.snocInd with
    | nil => exact inverse H k _
    | snoc a d ih =>
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil,at_child,← ih]
      exact inverse H k _
  funext a
  exact congrArg (fun q : Cell H k => out (H.play q.1)) (run a)

end Task.Ordered


variable {l : Nat}

/-- All the data, including C and both graph bounds, are obtained
from the machine and guard. The proof field is erased at runtime. -/
structure Family (S : STree l) (X : Aut l) where
  control : Nat
  get : (k : Nat) → Generator l control S.tabulate.counters k
  good : ∀ k, X.accepts (get k).tree ∧ S.high (get k).tree k

def witnesses (S : STree l) (X : Aut l)
    (neg : trees.adapt.test S (guard X) = false) : Family S X :=
  let T := S.tabulate
  let F := joint T (guard X)
  let a := pick F.vertices (fun x => F.initial x && Monitor.test F.arena (F.beginAt x)) (by
    have win : F.test solver = true := by
      change (!F.test solver) = false at neg
      simpa using neg
    obtain ⟨x,_,ok⟩ := List.any_eq_true.mp win
    exact ⟨x,ok⟩)
  let ctrl := Monitor.extract F.arena (F.beginAt a.val) (Bool.and_eq_true_iff.mp a.property).2
  let H := ctrl.1
  letI : DecidableEq H.S := ctrl.2
  let out : F.U → Fin l := fun u => u.1
  { control := Task.Ordered.number H
    get := fun k => Task.Ordered.build H k out
    good := by
      intro k
      obtain ⟨low,high⟩ := Joint.project_moves T (guard X) _ k a.val _ _
        (Bool.and_eq_true_iff.mp a.property).1 (Task.Ordered.realizes H k)
      erw [Task.Ordered.unfold_build H k out]
      exact ⟨(guard_iff ..).mp low,(S.tabulate_iff ..).mp high⟩ }

end Index.Limit
