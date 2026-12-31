import Cost.GenericSentence
import Cost.PilotSafetyHard

/-! A literal fixed ordinary matrix on ordinary input letters. The
first existential block may also choose a one-set encoding of those
letters. The formula checks only prescribed suffixes. -/
namespace Cost.Computation.Safety
open Index Index.Factor Syntax
open Machine.Shape (alphabet RawCost)
open Machine.Shape.Five (FO)
open Machine.Shape.Five.External (raw Value)
open Projection (rawInput)
open Projection.Code (suffix)

variable {V : Type} {k n l : Nat}

def follow (v : V) : Addr → {n : Nat} → Fin n → Generic.FO V n
  | [],_,i => .member i v
  | d :: w,_,i => .ex (.conj (.child i.succ d 0) (follow v w 0))

theorem follow_iff (v : V) (w : Addr) (i : Fin n) (t : Addr → V → Bool) (ρ : Fin n → Addr) :
    (follow v w i).eval t ρ ↔ t (ρ i ++ w) v = true := by
  induction w generalizing n with
  | nil => simp [follow,Generic.FO.eval]
  | cons d w ih =>
    simp [follow,Generic.FO.eval,ih]

def isLetter (a : Bits k → Fin l) (i : Fin n) (name : Fin k → V) (j : Fin l) :=
  Generic.FO.some ((letters k).elems.filter (fun u => decide (a u = j)))
    (fun u => Generic.bits i name u)

theorem isLetter_iff (a : Bits k → Fin l) (i : Fin n) (name : Fin k → V) (j : Fin l)
    (t : Addr → V → Bool) (ρ : Fin n → Addr) :
    (isLetter a i name j).eval t ρ ↔ a (fun v => t (ρ i) (name v)) = j := by
  simp [isLetter,Generic.bits_iff,(letters k).covers]

def links (a : Bits k → Fin l) : Generic.FO (Fin k ⊕ Unit) 0 :=
  Generic.FO.all (Generic.FO.every (List.finRange l) (fun j =>
    let x := isLetter a 0 Sum.inl j
    let y := follow (.inr ()) (suffix j) 0
    (x.implies y).conj (y.implies x)))

def bundle (t : Track k) (T : Addr → Bool) := fun u => Sum.elim (t u) (fun _ : Unit => T u)

def agrees (a : Bits k → Fin l) (t : Track k) (T : Addr → Bool) :=
  ∀ u j, T (u ++ suffix j) = true ↔ a (t u) = j

theorem links_iff (a : Bits k → Fin l) (t : Track k) (T : Addr → Bool) :
    (links a).compile.eval (Formula.env ∘ bundle t T) ↔ agrees a t T := by
  rw [Generic.closedFO_iff]
  simp only [links,Generic.FO.eval_all,Generic.FO.eval_every,List.mem_finRange,true_implies,
    Generic.FO.eval,Generic.FO.eval_implies,isLetter_iff,follow_iff]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.mpr,h.mp⟩⟩

theorem realize (a : Bits k → Fin l) (t : Track k) : ∃ T, agrees a t T := by
  let d : Addr → Bits l := fun u j => decide (a (t u) = j)
  refine ⟨Projection.Code.encode d,fun u j => ?_⟩
  have eq := congrFun (congrFun (Projection.Code.decode_encode d) u) j
  exact (iff_of_eq (congrArg (· = true) eq)).trans decide_eq_true_iff

variable {α : Type} (ls : Listing α) (a : Bits k → Fin (width ls))

theorem decode_agrees {t : Track k} {T : Addr → Bool} (h : agrees a t T) :
    (raw ls).decode T = rawInput ls (fun u => a (t u)) := by
  funext u
  have yes : ∃ j : Fin (raw ls).Width, Projection.Code.decode T u j = true := ⟨_,(h u _).mpr rfl⟩
  change (raw ls).unpack (Projection.Code.decode T u) = _
  rw [Machine.Shape.Five.Codec.unpack,dite_eq_left yes]
  exact congrArg (alphabet ls).read ((h u _).mp yes.choose_spec).symm

def route : Var (Fin k ⊕ Unit) 0 → Var Empty (k+1)
  | .inl (.inl i) => .inr i.succ
  | .inl (.inr _) => .inr 0
  | .inr i => Fin.elim0 i

def extend4 (f : Var V n → Var Empty (k+1)) :=
  Blocks.lift (Blocks.lift (Blocks.lift (Blocks.lift f)))

def matrix (a : Bits k → Fin l) (F : FO) : MSO Empty (k+5) :=
  .conj (Blocks.change (links a).compile (fun i => .inr (variableIndex (route i)).succ.succ.succ.succ))
    (Blocks.change (Embed.ordinary F) (extend4 (Blocks.lift Blocks.nil)))

def cost (a : Bits k → Fin l) (F : FO) : Formula Empty k :=
  .ex (.ex (.all (.ex (.ex (.conj (.plain (matrix a F)) (.size (.inr 0)))))))

theorem cost_order (F : FO) : Blocks.InOrder [true,false,true] (cost a F) :=
  ⟨2,_,rfl,1,_,rfl,2,_,rfl,rfl⟩

theorem cost_iff (F : FO) (b : Nat) (t : Track k) :
    sat (cost a F) b t ↔ ∃ T, agrees a t T ∧ Value F T b := by
  have g (T X U P Z : Addr → Bool) : (fun u =>
      Syntax.push (Syntax.push (Syntax.push (Syntax.push (Syntax.push (env t) T) X) U) P) Z u ∘
      (fun i => .inr (variableIndex (route (k := k) i)).succ.succ.succ.succ)) =
      Formula.env ∘ bundle t T := by
    funext u i
    rcases i with (_ | _)|i
    · rfl
    · rfl
    · exact Fin.elim0 i
  have empty : (fun u => env t u ∘ (Blocks.nil : Var Empty 0 → Var Empty k)) = Formula.blank := by
    funext u i
    cases i with
    | inl v => exact nomatch v
    | inr i => exact Fin.elim0 i
  simp only [sat,cost,Formula.eval,matrix,MSO.eval,Blocks.change_iff,extend4,Blocks.lifted,
    links_iff,g,empty]
  apply exists_congr
  intro T
  rw [← Parse.inner_iff]
  simp only [Parse.inner,Formula.eval]
  constructor
  · rintro ⟨X,h⟩
    obtain ⟨_,_,⟨a,_⟩,_⟩ := h (fun _ => false)
    refine ⟨a,X,fun U => ?_⟩
    obtain ⟨P,Z,⟨_,e⟩,s⟩ := h U
    exact ⟨P,Z,e,s⟩
  · rintro ⟨d,X,h⟩
    refine ⟨X,fun U => ?_⟩
    obtain ⟨P,Z,e,s⟩ := h U
    exact ⟨P,Z,⟨d,e⟩,s⟩

theorem actual {F : FO} {r : RawCost α} (h : represents ls F r) (b : Nat) (t : Track k) :
    sat (cost a F) b t ↔ r (rawInput ls (fun u => a (t u))) b := by
  rw [cost_iff]
  constructor
  · rintro ⟨T,g,s⟩
    rw [← decode_agrees ls a g,← h]
    exact s
  · intro s
    obtain ⟨T,g⟩ := realize a t
    exact ⟨T,g,(h ..).mpr (by rwa [decode_agrees ls a g])⟩

end Cost.Computation.Safety
