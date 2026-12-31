import Index.Numbering

/-! The word algorithm can work solely on natural sizes
and tables indexed by Fin. Input carriers may have repeated entries
in their listings. Only the letters need a computable encoding. -/
namespace Index
open Factor

structure WordTable (l : Nat) where
  states : Nat
  counters : Nat
  initial : Fin states → Bool
  legal : Fin states → Fin l → Fin states → Bool
  priority : Fin states → Fin l → Fin states → Nat
  action : Fin states → Fin l → Fin states → Fin counters → BOp

def WordTable.machine {l : Nat} (T : WordTable l) : BWord (Fin l) where
  Q := Fin T.states
  C := Fin T.counters
  states := .fin _
  counters := .fin _
  initial := T.initial
  legal := T.legal
  priority := T.priority
  action := T.action

structure WordAlgorithm where
  convert : {l : Nat} → WordTable l → SWord (Fin l)
  correct : ∀ {l : Nat} (T : WordTable l),
    (convert T).equivalent T.machine ∧ (convert T).historyDeterministic

variable {X Y : Type}
def BWord.tabulate (B : BWord X) (xs : Listing X) : WordTable xs.elems.length where
  states := B.states.elems.length
  counters := B.counters.elems.length
  initial i := B.initial (B.states.read i)
  legal i a j := B.legal (B.states.read i) (xs.read a) (B.states.read j)
  priority i a j := B.priority (B.states.read i) (xs.read a) (B.states.read j)
  action i a j c := B.action (B.states.read i) (xs.read a) (B.states.read j) (B.counters.read c)

theorem BWord.tabulate_low (B : BWord X) (xs : Listing X)
    (s : Nat → xs.Id) (h : Nat) :
    (B.tabulate xs).machine.low s h ↔ B.low (fun i => xs.read (s i)) h := by
  constructor
  · rintro ⟨q,init,legal,par,counts⟩
    refine ⟨fun i => B.states.read (q i),init,legal,par,?_⟩
    intro c n
    obtain ⟨j,rfl⟩ := B.counters.onto c
    exact counts j n
  · rintro ⟨q,init,legal,par,counts⟩
    obtain ⟨r,rep⟩ := Classical.axiomOfChoice (fun i => B.states.onto (q i))
    have same : q = fun i => B.states.read (r i) := (funext rep).symm
    rw [same] at init legal par counts
    exact ⟨r,init,legal,par,fun j => counts (B.counters.read j)⟩

namespace SWord
variable (S : SWord Y) (enc : X → Y)
def preimage : SWord X where
  states := S.states
  moves := S.moves
  counters := S.counters
  start := S.start
  legal i x := S.legal i (enc x)
  next i x := S.next i (enc x)
  priority i x := S.priority i (enc x)
  action i x := S.action i (enc x)

theorem preimage_high (s : Nat → X) (u : Nat → S.Out) (k : Nat) :
    (S.preimage enc).high s u k ↔ S.high (fun i => enc (s i)) u k := by
  have same : (S.preimage enc).state s u = S.state (fun i => enc (s i)) u := by
    funext i
    induction i with
    | zero => rfl
    | succ i ih => erw [state,state,ih]; rfl
  unfold high
  rw [same]
  rfl

theorem preimage_hd (hd : S.historyDeterministic) : (S.preimage enc).historyDeterministic := by
  intro k
  obtain ⟨c,σ,ok⟩ := hd k
  refine ⟨c,fun a x => σ (a.map enc) (enc x),?_⟩
  rintro s ⟨u,good⟩
  apply (S.preimage_high enc _ _ _).mpr
  have large := ok (fun i => enc (s i)) ⟨u,(S.preimage_high enc _ _ _).mp good⟩
  simpa only [Odd.pref,List.map_map,Function.comp_def] using large
end SWord

def WordAlgorithm.adapt (W : WordAlgorithm) : WordConversion where
  convert xs B := (W.convert (B.tabulate xs)).preimage xs.code
  correct xs B := by
    obtain ⟨⟨up,down⟩,hd⟩ := W.correct (B.tabulate xs)
    let S := W.convert (B.tabulate xs)
    have low (s : Nat → _) (b : Nat) :
        (B.tabulate xs).machine.low (fun i => xs.code (s i)) b ↔ B.low s b := by
      rw [B.tabulate_low]
      simp only [Listing.read_code]
    refine ⟨⟨?_,?_⟩,S.preimage_hd xs.code hd⟩
    · intro b
      obtain ⟨k,le⟩ := up b
      exact ⟨k,fun s small ⟨u,big⟩ => le _ ((low s b).mpr small)
        ⟨u,(S.preimage_high xs.code s u k).mp big⟩⟩
    · intro k
      obtain ⟨b,le⟩ := down k
      exact ⟨b,fun s small => (low s b).mp (le _ (fun ⟨u,big⟩ =>
        small ⟨u,(S.preimage_high xs.code s u k).mpr big⟩))⟩

end Index
