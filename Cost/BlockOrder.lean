import Cost.Blocks

namespace Cost.Syntax.Blocks
open Index Index.Factor Four
variable {n m : Nat} {V : Type}

/-- Name the added coordinates in reverse binding order. -/
def append (f : Var Empty n → V) : {k : Nat} → (Fin k → V) → Var Empty (n+k) → V
  | 0,_ => f
  | k+1,g => Sum.elim Empty.elim (Fin.cases (g 0)
      (fun i => append (k := k) f (fun j => g j.succ) (.inr i)))

theorem append_spec (f : Var Empty n → V) (g : Fin m → V) (t : Addr → V → Bool) :
    (fun u => t u ∘ append f g) = add (fun u => t u ∘ f) (fun u => t u ∘ g) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [add, show (fun u (i : Fin k) => (t u ∘ g) i.succ) =
      (fun u => t u ∘ (fun j : Fin k => g j.succ)) from rfl, ← ih]
    funext u x
    cases x with
    | inl v => exact nomatch v
    | inr i => cases i using Fin.cases <;> simp [append,push,extend]

def nil : Var Empty 0 → V := Sum.elim Empty.elim Fin.elim0

def naming (x y z u : Nat) : Var Empty (0+x+y+z+u) → Names x y z u :=
  append (k := u) (append (k := z) (append (k := y)
    (append (k := x) nil .inl) (fun j => .inr (.inl j)))
    (fun k => .inr (.inr (.inl k)))) (fun i => .inr (.inr (.inr i)))

def sentence (x y z u : Nat) (p : Formula Empty (0+x+y+z+u)) : Formula.Closed :=
  wrap true x (wrap false y (wrap true z (wrap false u p)))

theorem solve_iff (x y z u : Nat) (p : Formula Empty (0+x+y+z+u)) (ok : flat p = true) :
    Four.solve (extract p (naming x y z u)) = true ↔ Embed.Finite (sentence x y z u p) := by
  rw [Four.solve_iff]
  simp only [Four.holds,Embed.Finite,sentence,some_iff,every_iff]
  apply exists_congr; intro b
  apply exists_congr; intro X
  apply forall_congr'; intro Y
  apply exists_congr; intro Z
  apply forall_congr'; intro U
  rw [extract_iff _ _ _ _ ok]
  let t := fun v => combine (X v) (Y v) (Z v) (U v)
  have e : (fun v => t v ∘ (nil : Var Empty 0 → Names x y z u)) = Formula.blank := by
    funext v i
    cases i with
    | inl a => exact nomatch a
    | inr a => exact Fin.elim0 a
  change p.eval b (fun v => t v ∘ naming x y z u) ↔ _
  rw [naming,append_spec,append_spec,append_spec,append_spec,e]
  exact Iff.rfl

def pop (e : Bool) : Formula Empty n → Option (Formula Empty (n+1))
  | .ex p => if e then some p else none
  | .all p => if e then none else some p
  | _ => none

def readBlock (e : Bool) (p : Formula Empty n) : (k : Nat) → Option (Formula Empty (n+k))
  | 0 => some p
  | k+1 => (readBlock e p k).bind (pop e)

theorem read_iff (e : Bool) (p : Formula Empty n) (k : Nat) (q : Formula Empty (n+k)) :
    readBlock e p k = some q ↔ p = wrap e k q := by
  induction k with
  | zero => simp [readBlock,wrap]
  | succ k ih =>
    have step (r : Formula Empty (n+k)) :
        pop e r = some q ↔ r = if e then Formula.ex q else Formula.all q := by
      cases r <;> cases e <;> simp [pop]
    simp only [readBlock,Option.bind_eq_some_iff,ih,step,wrap]
    simp

def trial (p : Formula.Closed) (x y z u : Nat) : Bool :=
  ((readBlock true p x).bind fun a =>
    (readBlock false a y).bind fun b =>
      (readBlock true b z).bind fun c =>
        (readBlock false c u).map fun q => flat q && Four.solve (extract q (naming x y z u))) ==
          some true

theorem trial_iff (p : Formula.Closed) (x y z u : Nat) :
    trial p x y z u = true ↔
      (∃ q, flat q = true ∧ p = sentence x y z u q) ∧ Embed.Finite p := by
  simp only [trial,beq_iff_eq,Option.bind_eq_some_iff,Option.map_eq_some_iff,read_iff,
    Bool.and_eq_true]
  constructor
  · rintro ⟨a,rfl,b,rfl,c,rfl,q,rfl,h,yes⟩
    exact ⟨⟨q,h,rfl⟩,(solve_iff _ _ _ _ q h).mp yes⟩
  · rintro ⟨⟨q,h,rfl⟩,yes⟩
    exact ⟨_,rfl,_,rfl,_,rfl,q,rfl,h,(solve_iff _ _ _ _ q h).mpr yes⟩

def InOrder : List Bool → {n : Nat} → Formula Empty n → Prop
  | [],_,p => flat p = true
  | e :: l,n,p => ∃ k, ∃ q : Formula Empty (n+k), p = wrap e k q ∧ InOrder l q

theorem include_order {l r : List Bool} (sub : l.Sublist r) (p : Formula Empty n)
    (h : InOrder l p) : InOrder r p := by
  induction sub generalizing n with
  | slnil => exact h
  | cons _ _ ih => exact ⟨0,p,rfl,ih p h⟩
  | cons_cons _ _ ih =>
    obtain ⟨k,q,rfl,g⟩ := h
    exact ⟨k,q,rfl,ih q g⟩

def depth : {n : Nat} → Formula Empty n → Nat
  | _,.all p | _,.ex p => depth p + 1
  | _,_ => 0

theorem depth_wrap (e : Bool) (k : Nat) (p : Formula Empty (n+k)) :
    depth (wrap e k p) = depth p + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wrap,ih]; cases e <;> simp [depth] <;> omega

/-- Infer all block lengths. Multiple decompositions, including those
with empty blocks between like quantifiers, have the same semantics. -/
def check (p : Formula.Closed) : Bool :=
  let ks := List.range (depth p + 1)
  ks.any fun x => ks.any fun y => ks.any fun z => ks.any (trial p x y z)

theorem check_iff (p : Formula.Closed) :
    check p = true ↔ InOrder [true,false,true,false] p ∧ Embed.Finite p := by
  simp only [check,List.any_eq_true,List.mem_range,trial_iff]
  constructor
  · rintro ⟨x,_,y,_,z,_,u,_,⟨q,h,rfl⟩,yes⟩
    exact ⟨⟨x,_,rfl,y,_,rfl,z,_,rfl,u,q,rfl,h⟩,yes⟩
  · rintro ⟨⟨x,a,rfl,y,b,rfl,z,c,rfl,u,q,rfl,h⟩,yes⟩
    refine ⟨x,?_,y,?_,z,?_,u,?_,⟨q,h,rfl⟩,yes⟩ <;> simp only [depth_wrap] <;> omega

theorem three (e : Bool) (p : Formula.Closed) (h : InOrder [e,!e,e] p) :
    check p = true ↔ Embed.Finite p := by
  have sub : [e,!e,e].Sublist [true,false,true,false] := by
    cases e
    · exact List.Sublist.cons _ (List.Sublist.refl _)
    · exact .cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))
  exact (check_iff p).trans ⟨And.right,fun a => ⟨include_order sub p h,a⟩⟩

open Cost.Machine Cost.Machine.Shape.Five

theorem hard_member (F : FO) : InOrder [false,true,false,true] (Embed.hard F) :=
  ⟨1,_,rfl,1,_,rfl,1,_,rfl,2,_,rfl,rfl⟩

def alternating : Bool → Nat → List Bool
  | _,0 => []
  | e,k+1 => e :: alternating (!e) k

theorem longer (e : Bool) (k : Nat) :
    [false,true,false,true].Sublist (alternating e (k+5)) := by
  cases e
  · exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))
  · exact .cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))

/-- The arithmetic completeness and diagonal statements are for the
iteration parameter. Every generated sentence really has the specified
order, and the general threshold search uses the same scoped syntax. -/
theorem hard_order (l : List Bool) (sub : [false,true,false,true].Sublist l) :
    ∃ (Φ : Template) (C : Bool → Template) (B : Bool → FO),
      (∀ i, InOrder l (Embed.family Φ C B i)) ∧
      Complete SigmaOne (fun i => Embed.Finite (Embed.family Φ C B i)) ∧
      ¬ DecidableProblem (fun i => Embed.Finite (Embed.family Φ C B i)) ∧
      ¬ SigmaOne (fun i => ¬ Embed.Finite (Embed.family Φ C B i)) := by
  obtain ⟨Φ,C,B,g⟩ := Embed.syntax_complete
  exact ⟨Φ,C,B,fun _ => include_order sub _ (hard_member _),g⟩

end Cost.Syntax.Blocks
