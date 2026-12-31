import Cost.Run
import Index.Thresholds

namespace Cost.Multi
open Index Index.Round

theorem shift {p q : Nat → Nat} (n : Nat) (eq : ∀ i, p (n+i) = q i) :
    MaxEven p ↔ MaxEven q := by
  constructor
  · rintro ⟨e,ev,f,k,h⟩
    refine ⟨e,ev,?_,k,fun i hi => by rw [← eq]; exact h _ (by omega)⟩
    intro m
    obtain ⟨i,hi,hit⟩ := f (n+m)
    exact ⟨i-n,by omega,by rwa [← eq,Nat.add_sub_of_le (by omega : n ≤ i)]⟩
  · rintro ⟨e,ev,f,k,h⟩
    refine ⟨e,ev,?_,n+k,?_⟩
    · intro m
      obtain ⟨i,hi,hit⟩ := f m
      exact ⟨n+i,by omega,by rwa [eq]⟩
    · intro i hi
      obtain ⟨j,rfl⟩ : ∃ j, i = n+j := ⟨i-n,by omega⟩
      rw [eq]
      exact h j (by omega)

namespace Game
variable {l : Nat} {G : Game l} {t : InputTree l} {p : G.P} {b : Nat} {T : G.Table}

theorem wins_cheap (w : G.Wins t b p) (ok : G.Valid t T) : G.Cheap t T p b := by
  obtain ⟨P,x,init⟩ := w
  let play (y : P.S × G.Mem) := P.play y.1
  let side (y : P.S × G.Mem) : G.Side := ((P.pos y.1).1,y.2)
  let pair (y : P.S × G.Mem) := G.answer T (side y) (play y)
  let next (y : P.S × G.Mem) := (P.update y.1 (pair y).1,(pair y).2)
  let f : Nat → P.S × G.Mem := Nat.rec (x,G.initial) (fun _ y => next y)
  let r : G.Play := ⟨fun i => side (f i),fun i => play (f i)⟩
  have en (i) : G.enabledAt t (r.s i).1 (r.a i) := (P.legal (f i).1).2
  have live (i) (no : ¬r.End t i) :
      ¬ (exits t (G.original b)).stop (P.pos (f i).1) (r.a i) (r.response T i) :=
    fun ne => ne (ok _ _ _ (en i) (Classical.byContradiction fun h => no ⟨en i,h⟩))
  have edge (i) (no : ¬r.End t i) :
      P.pos (f (i+1)).1 = advance t (G.original b) (P.pos (f i).1)
        (r.a i) (r.response T i) := P.step _ _ (live i no)
  have st (i) (no : ¬r.End t i) : r.Step t T i :=
    ⟨en i,Classical.byContradiction (live i no),Prod.ext (congrArg (fun z : G.V G.Counts => z.1) (edge i no)) rfl⟩
  have cap (i) (path : ∀ j < i, ¬r.End t j) (c) : r.value t T i c ≤ b := by
    suffices eq : r.value t T i c = (P.pos (f i).1).2.2 c from
      eq.symm ▸ (P.legal (f i).1).1 c
    induction i with
    | zero =>
      change 0 = (P.pos x).2.2 c
      rw [init]
      rfl
    | succ i ih =>
      rw [edge i (path i (by omega))]
      change (r.op t T i c).apply (r.value t T i c) = _
      rw [ih (fun j hj => path j (by omega))]
      rfl
  refine ⟨r,Prod.ext (congrArg (fun z : G.V G.Counts => z.1) init) rfl,?_⟩
  by_cases ends : ∃ i, r.End t i
  · obtain ⟨n,stop,first⟩ := least_nat ends
    have no (i) (hi : i < n) := fun h => Nat.not_le_of_lt hi (first i h)
    exact .inl ⟨n,stop,fun i hi => st i (no i hi),
      fun i hi => cap i (fun j hj => no j (by omega))⟩
  have no (i) : ¬r.End t i := fun e => ends ⟨i,e⟩
  have fair := P.inf (fun i => (f i).1) (r.response T) (fun i => live i (no i)) (fun _ => rfl) false
  refine .inr ⟨fun i => st i (no i),?_,fun i => cap i (fun j _ => no j)⟩
  apply (shift (p := fun i => (P.pos (f i).1).2.1.val) 1 ?_).mp fair
  intro i
  rw [Nat.add_comm 1 i]
  exact congrArg (fun z : G.V G.Counts => z.2.1.val) (edge i (no i))

theorem memory_count (G : Game l) :
    G.memories.elems.length = Counter.factorial G.digits * (1+G.slots) := by
  simp [memories,Listing.prod_len,Listing.fin_len,Counter.orders_length,Nat.add_comm]

variable (G)

def Marked (t : InputTree l) (mark : Fin l → G.Q → Bool) (p : G.P) :=
  mark (t p.1) p.2 = true

def Low (t : InputTree l) (mark : Fin l → G.Q → Bool) (b : Nat) :=
  ∃ p, G.Marked t mark p ∧ G.Wins t b p

def Respond (t : InputTree l) (mark : Fin l → G.Q → Bool) (b : Nat) :=
  ∀ T, G.Valid t T → ∃ p, G.Marked t mark p ∧ G.Cheap t T p b

theorem sandwich (t : InputTree l) (mark : Fin l → G.Q → Bool) (h : Nat) :
    (G.Low t mark h → G.Respond t mark h) ∧ (G.Respond t mark h → G.Low t mark (G.cost h)) := by
  constructor
  · rintro ⟨p,m,w⟩ T ok
    exact ⟨p,m,wins_cheap w ok⟩
  intro u
  obtain ⟨T,ok,spoil⟩ := G.simultaneous t h
  obtain ⟨p,m,v⟩ := u T ok
  exact ⟨p,m,Classical.byContradiction fun bad => spoil p bad v⟩

end Game
end Cost.Multi
