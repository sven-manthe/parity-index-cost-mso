import Cost.PilotComplete
import Cost.PilotComparison

/-! Move the varying ordinary domain formula inside each cost.
All inputs have just one free set. The guard assigns the same set to
four of the five tracks, leaving the first track free. -/
namespace Cost.Computation
open Pilot Pilot.Finite Index Index.Factor Syntax Machine Machine.Shape.Five
open scoped Classical

def sameSet (i : Fin 5) : MSO Empty 5 :=
  .conj (.subset (.inr i) (.inr 3)) (.subset (.inr 3) (.inr i))

def copies : MSO Empty 5 := .conj (sameSet 2) (.conj (sameSet 1) (sameSet 0))

def gate (D : FO) : MSO Empty 1 :=
  .ex (.ex (.ex (.ex (.conj (Embed.ordinary D) copies))))

def masked (F D : FO) : Formula Empty 1 :=
  .disj (.plain (.neg (gate D))) (Parse.inner F)

theorem sameSet_iff (i : Fin 5) (t : Addr → Env Empty 5) :
    (sameSet i).eval t ↔ (fun u => t u (.inr i)) = (fun u => t u (.inr 3)) := by
  simp only [sameSet,MSO.eval]
  exact ⟨fun ⟨h,g⟩ => funext fun u => Bool.eq_iff_iff.mpr ⟨h u,g u⟩,
    fun eq => ⟨fun u => (Bool.eq_iff_iff.mp (congrFun eq u)).mp,
      fun u => (Bool.eq_iff_iff.mp (congrFun eq u)).mpr⟩⟩

theorem gate_iff (D : FO) (T : Addr → Bool) :
    (gate D).eval (fun u => Parse.first (T u)) ↔ External.Restricted D T := by
  simp only [gate,copies,MSO.eval,sameSet_iff]
  apply exists_congr
  intro X
  let t U P Z := Syntax.push (Syntax.push (Syntax.push (Syntax.push
    (fun u => Parse.first (T u)) X) U) P) Z
  change (∃ U P Z, (Embed.ordinary D).eval (t U P Z) ∧ U = X ∧ P = X ∧ Z = X) ↔ _
  have ok : (Embed.ordinary D).eval (t X X X) ↔
      D.eval (assign T X X X X) (fun _ => []) := by
    rw [Embed.ordinary_iff]
    have eq : (fun a u => t X X X u (Embed.names a)) = assign T X X X X := by
      funext a u
      cases a <;> rfl
    rw [eq]
  exact ⟨by rintro ⟨_,_,_,h,rfl,rfl,rfl⟩; exact ok.mp h,
    fun g => ⟨X,X,X,ok.mpr g,rfl,rfl,rfl⟩⟩

theorem masked_iff (F D : FO) (b : Nat) (t : Track 1) :
    sat (masked F D) b t ↔
      (¬ External.Restricted D (fun u => t u 0)) ∨ External.Value F (fun u => t u 0) b := by
  have eq : env t = (fun u => Parse.first (t u 0)) := by
    funext u i
    cases i with
    | inl v => exact nomatch v
    | inr i =>
      have : i = 0 := by omega
      subst i
      rfl
  simp only [sat,masked,eq,Formula.eval,MSO.eval,gate_iff,Parse.inner_iff]

theorem masked_point (F J D : FO) (b c : Nat) :
    point (masked F D) (masked J D) b c ↔
      ∀ T, External.Restricted D T → External.Value J T b → External.Value F T c := by
  constructor
  · intro h T d g
    exact ((masked_iff ..).mp (h (fun u _ => T u) ((masked_iff ..).mpr (.inr g)))).resolve_left
      (fun no => no d)
  · intro h t g
    rw [masked_iff] at g ⊢
    by_cases yes : External.Restricted D (fun u => t u 0)
    · exact .inr (h _ yes (g.resolve_left (fun no => no yes)))
    · exact .inl yes

theorem masked_dom (F J D : FO) :
    dominates (masked F D) (masked J D) ↔ External.CompareOn F J D :=
  forall_congr' fun _ => exists_congr fun _ => masked_point ..

variable {X : Type 1} {e : X → Store} {n : Nat} {z : X → Nat}

theorem masked_build (F : FO) (hz : Builds e n z) :
    Builds e n (fun x => code (masked F (Parse.parse (z x)))) := by
  apply (append (append (constant (pack [token .disj 1, token .plain 1, token .neg 1,
    token .ex 1, token .ex 2, token .ex 3, token .ex 4, token .conj 5]))
    (ordinary_parse_build hz))
    (constant (pack (ordinary copies ++ word (Parse.inner F))))).congr
  intro x
  simp only [code,masked,gate,word,ordinary,List.cons_append,List.append_assoc,List.nil_append]

end Cost.Computation
