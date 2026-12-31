import Index.Cost
/-! Place the factor tester on a full branch, including its initial
unbounded but finite search. Shared directed prefixes determine
shared input histories for a causal resolver. -/
namespace Index.Factor.Word
open Odd
variable {G : Game} {m h : Nat} {t : Tree G} {R : Pos G → Prop}
    {T : Table G m} {i : Fin m}

abbrev Ray := Nat → Bool
def fromRoot (δ : Ray) : Branch := ⟨pref δ,δ,pref_succ δ⟩
def suffix (δ : Ray) (n : Nat) : Branch :=
  ⟨fun j => pref δ (n+j),fun j => δ (n+j),fun j => pref_succ δ (n+j)⟩

def extend (β : Branch) : Ray := fun j =>
  if hj : j < (β.addr 0).length then (β.addr 0)[j] else β.dir (j-(β.addr 0).length)

theorem recover (β : Branch) : suffix (extend β) (β.addr 0).length = β := by
  let n := (β.addr 0).length
  have dir (j : Nat) : extend β (n+j) = β.dir j := by simp [extend,n]; intro; omega
  have addr (j : Nat) : pref (extend β) (n+j) = β.addr j := by
    induction j with
    | zero =>
      apply List.ext_getElem (by simp [pref,n])
      intro i _ hi
      simp [pref,extend,hi]
    | succ j ih =>
      rw [← Nat.add_assoc,pref_succ,ih,dir,β.next]
  have ext {a b : Branch} (ea : a.addr = b.addr) (ed : a.dir = b.dir) : a = b := by
    cases a; cases b; cases ea; cases ed; rfl
  exact ext (funext addr) (funext dir)

def search (s : Input G m) (i : Fin m) (h : Nat) :=
  ∃ n, Accepts (fun j => s (n+j)) i h

theorem search_iff :
    Cheap t R T i h ↔ ∃ δ, search (read t R T (fromRoot δ)) i h := by
  constructor
  · rintro ⟨β,ok⟩
    refine ⟨extend β,(β.addr 0).length,?_⟩
    change Accepts (read t R T (suffix (extend β) (β.addr 0).length)) i h
    rwa [recover]
  · rintro ⟨δ,n,ok⟩
    exact ⟨suffix δ n,ok⟩

noncomputable def symbol (t : Tree G) (R : Pos G → Prop) (T : Table G m) (a : Addr) (d : Bool) :
    Symbol G m := ⟨t a,fun q => mask (R (a,q)),fun q => T (a,q),d⟩

noncomputable def history (t : Tree G) (R : Pos G → Prop) (T : Table G m) (a : Addr) : List (Symbol G m) :=
  (List.range a.length).map fun j => symbol t R T (a.take j) (a[j]?.getD false)

theorem history_eq (δ : Ray) (n : Nat) :
    history t R T (pref δ n) = pref (read t R T (fromRoot δ)) n := by
  unfold history
  rw [show (pref δ n).length = n by simp [pref]]
  apply List.map_congr_left
  intro j hj
  have lt := List.mem_range.mp hj
  have take : (pref δ n).take j = pref δ j := by
    simp [pref,← List.map_take,List.take_range,Nat.min_eq_left (Nat.le_of_lt lt)]
  have dir : (pref δ n)[j]? = some (δ j) := by
    rw [List.getElem?_eq_getElem (by simp [pref,lt])]
    simp [pref]
  rw [take,dir]
  rfl

end Index.Factor.Word
