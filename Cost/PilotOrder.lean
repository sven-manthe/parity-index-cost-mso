import Cost.PilotJudge

/-! Syntactic validation on all numbers, with zero-length blocks.
After testing the suffix, repack the entire input to ensure that no
malformed numeral or out-of-scope variable is accepted. -/
namespace Cost.Computation.Grammar
open Pilot Pilot.Finite Index Syntax Syntax.Blocks
open scoped Classical
variable {X : Type 1} {e : X → Store} {n : Nat}
    {k j z : X → Nat}

def block (a : Bool) (k j : Nat) :=
  (List.range j).map fun i => token (if a then .ex else .all) (k+i)

theorem word_wrap {k : Nat} (a : Bool) (j : Nat) (p : Formula Empty (k+j)) :
    word (wrap a j p) = block a k j ++ word p := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [wrap,ih]
    cases a <;> simp [block,List.range_succ,word]

theorem block_program (a : Bool) (hk : Builds e n k) (hj : Builds e n j) :
    Listed e n (fun x => block a (k x) (j x)) := by
  apply maps (fun x => List.range (j x)) (fun _ => id) _ (by simpa using Games.range hj)
  intro Y d m p h i b
  exact (constant _).pair ((h hk).add b)

def ordered (l : List Bool) (k z : Nat) :=
  ∃ p : Formula Empty k, InOrder l p ∧ code p = z

theorem flat_iff (k z : Nat) : z ∈ entries false (len z) k ↔ ordered [] k z := by
  unfold entries ordered
  rw [List.mem_map]
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨p,cost_flat p _ h,rfl⟩
  · rintro ⟨p,h,rfl⟩
    exact ⟨p,cost_mem p false _ (by simp [code,len_ok]) (.inr h),rfl⟩

theorem skip (xs ys : List Nat) : drop (pack (xs++ys)) xs.length = pack ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,List.length_cons,drop_succ,pack,tail,select_pair,ih]

def peeled (a : Bool) (l : List Bool) (k z j : Nat) :=
  ∃ q : Formula Empty (k+j), InOrder l q ∧ code q = drop z j ∧ code (wrap a j q) = z

theorem peel_iff (a : Bool) (l : List Bool) (k z : Nat) :
    ordered (a::l) k z ↔ ∃ j ≤ len z, peeled a l k z j := by
  constructor
  · rintro ⟨p,⟨j,q,rfl,h⟩,rfl⟩
    refine ⟨j,?_,q,h,?_,rfl⟩
    · simp [code,word_wrap,block,len_ok]
    · rw [code,code,word_wrap]
      simpa only [block,List.length_map,List.length_range] using
        (skip (block a k j) (word q)).symm
  · rintro ⟨j,_,q,h,_,rfl⟩
    exact ⟨_,⟨j,q,rfl,h⟩,rfl⟩

theorem order_program (l : List Bool) (hk : Builds e n k) (hz : Builds e n z) :
    Judges e n (fun x => ordered l (k x) (z x)) := by
  induction l generalizing X n with
  | nil =>
    apply ((enumerate false hz.len hk).lookup hz).congr
    intro x
    rw [lookup_eq]; apply congrArg Bool.toNat; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,flat_iff]
  | cons a l ih =>
    refine Judges.congr (P := fun x => ∃ j ≤ len (z x), peeled a l (k x) (z x) j)
      ?_ (fun _ => (peel_iff ..).symm)
    apply some_le hz.len
    intro Y d m p b j hj
    have suffix := ih ((b hk).add hj) ((b hz).drop hj)
    apply guarded suffix _ (by
      rintro y ⟨q,h,g,_⟩
      exact ⟨q,h,g⟩)
    intro Z D r u c good
    obtain ⟨q,hq⟩ := Classical.axiomOfChoice good
    have tail : Listed D r (fun x => word (q x)) :=
      (c ((b hz).drop hj)).congr (fun x => (hq x).2.symm)
    have repack := Pilot.append (block_program a (c (b hk)) (c hj)) tail
    apply judge (repack.equal (c (b hz)))
    intro x
    rw [decide_eq_true_eq]
    constructor
    · intro t
      exact ⟨q x,(hq x).1,(hq x).2,by rw [code,word_wrap]; exact t⟩
    · rintro ⟨p',_,eq,f⟩
      have g := code_inj (eq.trans (hq x).2.symm)
      subst p'
      rw [code,word_wrap] at f
      exact f

end Cost.Computation.Grammar
