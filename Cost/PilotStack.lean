import Cost.Token
import Cost.PilotRules

namespace Cost.Computation
open Pilot Index

variable {X : Type 1} {e : X → Store} {n : Nat}

namespace Op
def listing : Listing Op :=
  ⟨[bot,root,singleton,subset,child false,child true,size,neg,disj,conj,ex,all,plain],
    by intro i; cases i <;> simp⟩

def tag (i : Op) := Games.number listing i

def rule : Op → Rule
  | bot => .atom (fun _ => Unit) (fun _ _ => 0) (fun _ _ _ _ => False)
      (fun _ h _ _ => Lang.bot h)
  | root => .atom Fin (fun _ i => i.val) (fun _ _ i t => t [] i = true)
      (fun a h _ x => Lang.root h x)
  | singleton => .atom Fin (fun _ i => i.val)
      (fun _ _ i t => ∃ v, ∀ u, t u i = true ↔ u = v) (fun a h _ x => Lang.singleton h x)
  | subset => .atom (fun k => Fin k × Fin k) (fun _ i => pair i.1.val i.2.val)
      (fun _ _ i t => ∀ u, t u i.1 = true → t u i.2 = true)
      (by
        intro Y d m l b a h _ x
        have i := x.head
        have j := x.tail
        simp only [head,tail,select_pair] at i j
        exact Lang.subset h i j)
  | child r => .atom (fun k => Fin k × Fin k) (fun _ i => pair i.1.val i.2.val)
      (fun _ _ i t => ∀ u, t u i.1 = true → t (u++[r]) i.2 = true)
      (by
        intro Y d m l b a h _ x
        have i := x.head
        have j := x.tail
        simp only [head,tail,select_pair] at i j
        exact Lang.child h i r j)
  | size => .atom Fin (fun _ i => i.val)
      (fun _ b i t => ¬ Prefix.AtLeast (b+1) (fun u => t u i = true))
      (fun a h b x => Lang.small h x b)
  | plain => .unary (fun _ p => p) (fun r => r)
  | neg => .unary (fun _ p t => ¬ p t) (fun r => r.neg)
  | disj => .binary (fun _ p q t => p t ∨ q t) (fun r s => r.or s)
  | conj => .binary (fun _ p q t => p t ∧ q t) (fun r s => r.and s)
  | ex => .binder (fun _ p t => ∃ s, p (cons t s)) (fun h r => Lang.ex h r)
  | all => .binder (fun _ p t => ∀ s, p (cons t s)) (fun h r => Lang.all h r)

def instruction (i : Op) (a : i.rule.Args) := pair i.tag (i.rule.key a)

end Op

def Step (b token : Nat) (S T : Spec) :=
  ∃ (i : Op) (a : i.rule.Args) (r : Spec), token = i.instruction a ∧
    S = i.rule.before b a r ∧ T = i.rule.after b a r

theorem doStep {b token z : X → Nat} {S T : X → Spec} (h : Builds e n b)
    (key : Builds e n token) (old : Builds e n z)
    (ok : ∀ x, Step (b x) (token x) (S x) (T x)) (val : ∀ x, S x (z x)) :
    Makes e n T := by
  obtain ⟨tag,hTag⟩ := Classical.axiomOfChoice ok
  have eq (x) : head (token x) = (tag x).tag := by
    obtain ⟨a,r,g,_⟩ := hTag x
    simp [g,Op.instruction,head,select_pair]
  apply dispatch Op.listing tag (fun i => ⟨_,key.head.equal (constant i.tag),fun x => by
    simp only [decide_eq_true_eq,eq,Op.tag,Games.number_eq]⟩)
  intro i Y d m p incl same
  have each (y) : ∃ (a : i.rule.Args) (r : Spec), token (p y) = i.instruction a ∧
      S (p y) = i.rule.before (b (p y)) a r ∧ T (p y) = i.rule.after (b (p y)) a r := by
    rw [← same y]
    exact hTag (p y)
  obtain ⟨a,hs⟩ := Classical.axiomOfChoice each
  obtain ⟨r,g⟩ := Classical.axiomOfChoice hs
  have q : Builds d m (fun y => i.rule.key (a y)) :=
    (incl key.tail).congr (by intro y; simp [(g y).1,Op.instruction,tail,select_pair])
  have v (y) : i.rule.before (b (p y)) (a y) (r y) (z (p y)) := by
    rw [← (g y).2.1]
    exact val _
  have f := i.rule.build _ a _ r (incl h) q (incl old) v
  exact (funext fun y => (g y).2.2).symm ▸ f

def Run (b : Nat) : List Nat → Spec → Spec → Prop
  | [],S,T => S = T
  | j::js,S,T => ∃ U, Run b js S U ∧ Step b j U T

theorem run_append (b : Nat) (xs ys : List Nat) (S T : Spec) :
    Run b (xs ++ ys) S T ↔ ∃ U, Run b ys S U ∧ Run b xs U T := by
  induction xs generalizing T with
  | nil => simp [Run]
  | cons j js ih =>
    simp only [List.cons_append,Run,ih]
    exact ⟨fun ⟨V,⟨U,h,g⟩,s⟩ => ⟨U,h,V,g,s⟩,fun ⟨U,h,V,g,s⟩ => ⟨V,⟨U,h,g⟩,s⟩⟩

theorem Run.join {b : Nat} {xs ys : List Nat} {S T U : Spec}
    (l : Run b xs U T) (r : Run b ys S U) : Run b (xs++ys) S T :=
  (run_append ..).mpr ⟨U,r,l⟩

end Cost.Computation
