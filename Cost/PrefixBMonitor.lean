import Cost.PrefixFixed
import Cost.PrefixMarking
import Cost.BTree

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

variable {l c : Nat}

abbrev Bits (c : Nat) := Fin c → Bool
abbrev MarkLetter (l c : Nat) := Fin l × Bits c × Bits c

def markAlphabet (l c : Nat) : Listing (MarkLetter l c) :=
  .prod (.fin l) (.prod (.arr c .bool) (.arr c .bool))

private def markEq (l c : Nat) : DecidableEq (MarkLetter l c) :=
  letI : DecidableEq (Bits c) := Listing.decFunc (.fin c)
  inferInstanceAs (DecidableEq (Fin l × Bits c × Bits c))

def markInput (t : InputTree l) (event marks : Addr → Bits c) :
    InputTree (markAlphabet l c).elems.length :=
  letI := markEq l c
  fun a => (markAlphabet l c).code (t a,event a,marks a)

def stepOp (event mark : Bool) : BOp :=
  if mark then .clear else if event then .incrementCheck else .hold

namespace BMonitor
variable (K : Aut (markAlphabet l c).elems.length)

abbrev Q := K.Q × Bits c × Bits c

def states : Listing (Q K) :=
  .prod (.fin K.states) (.prod (.arr c .bool) (.arr c .bool))

def moves : Listing (Q K × Q K) := (states K).prod (states K)

def stateEq : DecidableEq (Q K) :=
  letI : DecidableEq (Bits c) := Listing.decFunc (.fin c)
  inferInstanceAs (DecidableEq (K.Q × Bits c × Bits c))

def moveEq : DecidableEq (Q K × Q K) :=
  letI := stateEq K
  inferInstanceAs (DecidableEq (Q K × Q K))

def palette : List Nat := 0 :: (List.finRange K.states).map K.priority
def top : Nat := (palette K).max (by simp [palette])

theorem priority_le (q : K.Q) : K.priority q ≤ top K :=
  List.le_max_of_mem (l := palette K)
    (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := K.priority) (List.mem_finRange q)))

def chosen (u : (moves K).Id) (d : Bool) : Q K :=
  if d then ((moves K).read u).2 else ((moves K).read u).1

def machine : Cost.BTree l :=
  letI := stateEq K
  letI := markEq l c
  { states := (states K).elems.length
    actions := (moves K).elems.length
    digits := c
    pairs := top K
    initial := fun q => K.initial ((states K).read q).1
    enabled := fun a q u => K.delta
      ((markAlphabet l c).code (a,((states K).read q).2)) ((states K).read q).1
      (chosen K u false).1 (chosen K u true).1
    target := fun _ _ u d => (states K).code (chosen K u d)
    color := fun _ q _ _ => ⟨K.priority ((states K).read q).1,by
      have := priority_le K ((states K).read q).1
      omega⟩
    ops := fun _ _ u d i => stepOp ((chosen K u d).2.1 i) ((chosen K u d).2.2 i) }

theorem op_along (event marks : Addr → Bits c) (δ : Word.Ray) (i : Nat) (k : Fin c) :
    markOp (fun j => event (pref δ j) k) (fun j => marks (pref δ j) k) i =
      stepOp (event (pref δ (i+1)) k) (marks (pref δ (i+1)) k) := by
  unfold markOp stepOp
  cases m : marks (pref δ (i+1)) k <;> cases e : event (pref δ (i+1)) k <;> simp [m,e]

theorem machine_iff (t : InputTree l) (b : Nat) : (machine K).low t b ↔
    ∃ (event marks : Addr → Bits c), K.accepts (markInput t event marks) ∧
      ∀ δ : Word.Ray, ∀ k : Fin c, ∀ n,
        bCount (markOp (fun j => event (pref δ j) k) (fun j => marks (pref δ j) k)) n ≤ b := by
  letI := stateEq K
  letI := moveEq K
  letI := markEq l c
  constructor
  · rintro ⟨run⟩
    let row a := (states K).read (run.q a)
    let q a := (row a).1
    let event a := (row a).2.1
    let marks a := (row a).2.2
    have rowChild (a) (d) : row (a++[d]) = chosen K (run.a a) d := by
      change (states K).read (run.q (a++[d])) = _
      rw [run.step]
      exact Listing.read_code _ _
    have leg a : K.delta (markInput t event marks a) (q a) (q (a++[false])) (q (a++[true])) = true := by
      change K.delta _ _ (row (a++[false])).1 (row (a++[true])).1 = true
      rw [rowChild,rowChild]
      exact run.legal a
    refine ⟨event,marks,⟨q,⟨run.init,leg⟩,run.parity⟩,?_⟩
    intro δ k
    have eq (n) : bCount (markOp (fun j => event (pref δ j) k) (fun j => marks (pref δ j) k)) n =
        run.count (pref δ n) k := by
      induction n with
      | zero => rw [show pref δ 0 = [] from rfl,run.zero]; rfl
      | succ n ih =>
        rw [bCount,ih,op_along,Odd.pref_succ,run.update]
        change (stepOp ((row _).2.1 k) ((row _).2.2 k)).apply _ =
          (stepOp ((chosen K (run.a _) (δ n)).2.1 k) ((chosen K (run.a _) (δ n)).2.2 k)).apply _
        rw [rowChild]
    intro n
    rw [eq]
    exact run.cap _ _
  · rintro ⟨event,marks,⟨q,⟨init,leg⟩,fair⟩,peak⟩
    let row a : Q K := (q a,event a,marks a)
    let a (u : Addr) := (moves K).code (row (u++[false]),row (u++[true]))
    have child (u : Addr) (d : Bool) : chosen K (a u) d = row (u++[d]) := by
      cases d <;> simp [chosen,a]
    let counter := addressRun (fun _ : Fin c => 0) (fun u x d k =>
      (stepOp (event (u++[d]) k) (marks (u++[d]) k)).apply (x k))
    have step := addressRun_child (fun _ : Fin c => 0) (fun u x d k =>
      (stepOp (event (u++[d]) k) (marks (u++[d]) k)).apply (x k))
    have eq (δ : Word.Ray) (k) (n) : bCount
      (markOp (fun j => event (pref δ j) k) (fun j => marks (pref δ j) k)) n = counter (pref δ n) k := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [bCount,ih,op_along,Odd.pref_succ]
        exact congrFun (step (pref δ n) (δ n)).symm k
    refine ⟨{
      q := fun u => (states K).code (row u)
      a := a
      count := counter
      init := ?_
      zero := rfl
      legal := ?_
      step := ?_
      update := ?_
      cap := ?_
      parity := ?_
    }⟩
    · simpa [machine,row] using init
    · intro u
      simpa [machine,row,child,markInput] using leg u
    · intro u d
      change _ = (states K).code (chosen K (a u) d)
      rw [child]
    · intro u d
      exact (step u d).trans (funext fun k => by
        change (stepOp (event (u++[d]) k) (marks (u++[d]) k)).apply (counter u k) =
          (stepOp ((chosen K (a u) d).2.1 k) ((chosen K (a u) d).2.2 k)).apply (counter u k)
        rw [child])
    · intro u k
      obtain ⟨δ,addr,_⟩ := covers_address u false
      erw [← addr,← eq δ k u.length]
      exact peak δ k u.length
    · intro δ
      simpa [machine,row] using fair δ

end BMonitor
end Cost.Prefix
