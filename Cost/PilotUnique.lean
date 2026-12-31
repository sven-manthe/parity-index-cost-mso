import Cost.PilotSyntax

namespace Cost.Computation
open Pilot Index Syntax
variable {k : Nat}

theorem index_inj (x y : Var Empty k) :
    (variableIndex x).val = (variableIndex y).val ↔ x = y := by
  cases x with
  | inl v => exact nomatch v
  | inr i =>
    cases y with
    | inl v => exact nomatch v
    | inr j => simp [variableIndex,Fin.val_inj]

theorem tag_inj (a b : Op) : a.tag = b.tag ↔ a = b := Games.number_eq _ _ _

theorem ordinary_unique (p q : MSO Empty k) (s t : List Nat)
    (eq : ordinary p ++ s = ordinary q ++ t) : p = q ∧ s = t := by
  induction p generalizing s t with
  | disj p r i j | conj p r i j =>
    cases q <;> simp [ordinary,atom,token,pair_eq,tag_inj] at eq
    obtain ⟨rfl,h⟩ := i _ _ _ eq
    obtain ⟨rfl,h'⟩ := j _ _ _ h
    exact ⟨rfl,h'⟩
  | neg p i | ex p i =>
    cases q <;> simp [ordinary,atom,token,pair_eq,tag_inj] at eq
    obtain ⟨rfl,h⟩ := i _ _ _ eq
    exact ⟨rfl,h⟩
  | _ => cases q <;> simp [ordinary,atom,token,pair_eq,tag_inj,index_inj] at eq ⊢ <;>
      simp_all

theorem word_unique (p q : Formula Empty k) (s t : List Nat)
    (eq : word p ++ s = word q ++ t) : p = q ∧ s = t := by
  induction p generalizing s t with
  | disj p r i j | conj p r i j =>
    cases q <;> simp [word,atom,token,pair_eq,tag_inj] at eq
    obtain ⟨rfl,h⟩ := i _ _ _ eq
    obtain ⟨rfl,h'⟩ := j _ _ _ h
    exact ⟨rfl,h'⟩
  | all p i | ex p i =>
    cases q <;> simp [word,atom,token,pair_eq,tag_inj] at eq
    obtain ⟨rfl,h⟩ := i _ _ _ eq
    exact ⟨rfl,h⟩
  | plain p =>
    cases q <;> simp [word,atom,token,pair_eq,tag_inj] at eq
    obtain ⟨rfl,h⟩ := ordinary_unique _ _ _ _ eq
    exact ⟨rfl,h⟩
  | size _ => cases q <;> simp [word,atom,token,pair_eq,tag_inj,index_inj] at eq ⊢ <;>
      simp_all

theorem code_inj {p q : Formula Empty k} (h : code p = code q) : p = q :=
  (word_unique p q [] [] (by simp only [List.append_nil]; exact pack_inj h)).1

end Cost.Computation
