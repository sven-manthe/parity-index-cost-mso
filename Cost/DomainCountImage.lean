import Cost.DomainWord

/-! Present the equal-length blocks extracted from the two loops as
an instance of the general word coding lemma. -/
namespace Index.Domain.Count
open Factor Round
open Cost.Prefix.Deactivate (Generator)
variable {l : Nat}

structure WordCode (l : Nat) where
  clock : Clock
  frame : Bool → clock.Slot → Layer l
  regular : ∀ b j, ∃ n, Generated (frame b j).side n
  fixed : ∀ b j, j.val < clock.stem → frame b j = frame false j

namespace WordCode
variable (C : WordCode l)

def trace (w : Word.Ray) (i : Nat) :=
  C.frame (w (C.clock.block i)) (C.clock.slot i)

def encode (w : Word.Ray) := roll (C.trace w)

def Faithful := ∀ w v, C.encode w = C.encode v → w = v

theorem uncountable (P : Aut l) (inj : C.Faithful) (sub : ∀ w, P.accepts (C.encode w)) :
    ¬ CountableLanguage P := by
  rintro ⟨e,cover⟩
  classical
  let w (i : Nat) := decide (∃ x, e i = some (C.encode x) ∧ x i = false)
  obtain ⟨i,eq⟩ := cover _ (sub w)
  by_cases a : w i = false
  · have b : w i = true := decide_eq_true ⟨w,eq,a⟩
    rw [a] at b; cases b
  · have b : w i = true := by cases val : w i <;> simp_all
    obtain ⟨v,hv,vi⟩ := of_decide_eq_true b
    have same := inj _ _ (Option.some.inj (eq.symm.trans hv))
    exact a ((congrFun same i).trans vi)

open Encoding.WordCode (Code Stream layer)

private theorem convert (b j) : ∃ L, layer L = C.frame b j := by
  obtain ⟨n,i,r,g,e⟩ := C.regular b j
  let T : Encoding.Fixed l := ⟨n,i,r,g⟩
  have eq : T.tree = (C.frame b j).side := funext e
  exact ⟨⟨(C.frame b j).label,(C.frame b j).dir,T⟩,by simp [layer,eq]⟩

private def bits (w : Stream 2) : Word.Ray := fun i => decide (w i = 1)

private theorem asCode : ∃ D : Code 2 l, ∀ w, D.encode w = C.encode (bits w) := by
  obtain ⟨L,ok⟩ := Classical.axiomOfChoice (fun b => Classical.axiomOfChoice (C.convert b))
  let T := C.clock
  let A := List.ofFn (fun j : Fin T.stem =>
    L false (⟨j.val,by have := T.pos; omega⟩ : T.Slot))
  let B (a : Fin 2) := List.ofFn (fun j : Fin T.width =>
    L (decide (a = 1)) (⟨T.stem+j.val,by omega⟩ : T.Slot))
  let D : Code 2 l := ⟨A,B,by intro a; simpa [B] using T.pos⟩
  refine ⟨D,fun w => (D.expands_iff ..).mp ?_⟩
  let f := C.trace (bits w)
  refine ⟨fun n => roll (drop f (T.start n)),?_,fun n => ?_⟩
  · have eq : A.length = T.start 0 := by simp [A,Clock.start]
    change roll f = Encoding.fill A (roll (drop f (T.start 0)))
    rw [← eq]
    apply Code.fill_roll
    intro i hi
    have lt : i < T.stem := by simpa [A] using hi
    have s : (T.slot i).val = i := by simp [Clock.slot,lt]
    simp only [A,List.get_eq_getElem,List.getElem_ofFn,ok]
    exact (C.fixed _ (T.slot i) (by rw [s]; exact lt)).trans (congrArg (C.frame false) (Fin.ext s))
  · have eq : (B (w n)).length = T.width := by simp [B]
    change roll (drop f (T.start n)) = Encoding.fill (B (w n)) (roll (drop f (T.start (n+1))))
    rw [T.start_succ,← drop_drop,← eq]
    apply Code.fill_roll
    intro i hi
    obtain ⟨b,s⟩ := T.slice n i (by rwa [eq] at hi)
    simp only [B,List.get_eq_getElem,List.getElem_ofFn,ok]
    change C.frame (bits w (T.block _)) (T.slot _) = _
    rw [b]
    exact congrArg (C.frame _) (Fin.ext s)

theorem obstruction (P : Aut l) (inj : C.Faithful) (sub : ∀ w, P.accepts (C.encode w)) :
    ¬ Every P 0 1 := by
  obtain ⟨D,eq⟩ := C.asCode
  have faithful (w v) (e : D.encode w = D.encode v) : w = v := by
    rw [eq,eq] at e
    funext i
    have h := congrFun (inj _ _ e) i
    simp [bits] at h
    omega
  intro every
  apply D.infOnes_image faithful
  apply every
  intro t a
  obtain ⟨w,_,rfl⟩ := (D.image_iff ..).mp a
  rw [eq]; exact sub _

end WordCode
end Index.Domain.Count
