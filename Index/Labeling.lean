import Index.Search
import Index.ParityTransfer

/-! The fixed-cap run interpretation in the guide reduction.
Here each whole transition has exactly one actual outcome per direction.
This is an additional condition, not needed by simultaneous spoiling. -/
namespace Index.Factor
open Odd Classical

variable {G : Game} {t : Tree G} {q : Fin G.states} {h : Nat}

def Binary (t : Tree G) :=
  ∀ p a, enabled t p a → ∀ d : Bool, ∃ r, listed t p a r ∧
    Word.direction t (p,a,r) = d ∧
    ∀ s, listed t p a s → Word.direction t (p,a,s) = d → s = r

structure Labeling (G : Game) where
  state : Addr → Fin G.states
  offer : Addr → Offer G
  reply : Addr → Bool → Reply G

namespace Labeling
variable (L : Labeling G)

def pos (a : Addr) : Pos G := (a,L.state a)
def edge (a : Addr) (d : Bool) : Step G := (L.pos a,L.offer a,L.reply a d)
def ray (δ : Word.Ray) (i : Nat) := L.edge (pref δ i) (δ i)
def rev : Addr → History G
  | [] => []
  | d::a => rev a ++ [L.edge a.reverse d]
def past (a : Addr) := L.rev a.reverse

theorem child (a : Addr) (d : Bool) :
    L.past (a++[d]) = L.past a ++ [L.edge a d] := by
  simp [past,List.reverse_append,rev]

theorem past_eq (δ : Word.Ray) (n : Nat) : L.past (pref δ n) = pref (L.ray δ) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pref_succ,child,ih,pref_succ]; rfl

structure Valid (t : Tree G) (q : Fin G.states) (h : Nat) (L : Labeling G) : Prop where
  root : L.state [] = q
  enabledAt : ∀ a, enabled t (L.pos a) (L.offer a)
  listedAt : ∀ a d, listed t (L.pos a) (L.offer a) (L.reply a d)
  next : ∀ a d, nextPos t (L.pos a) (L.offer a) (L.reply a d) = L.pos (a++[d])
  safe : ∀ a, Safe t h (L.past a)
  accepts : ∀ δ, Parity (L.ray δ)

variable {L}

theorem source_accepts (v : Valid t q h L) (δ : Word.Ray) :
    ∃ p, p % 2 = 0 ∧ (∀ n, ∃ i ≥ n, source t (L.ray δ i) = p) ∧
      ∃ n, ∀ i ≥ n, source t (L.ray δ i) ≤ p :=
  parity_transfer (h := h) (fun n => (by have hs := v.safe (pref δ n); rw [past_eq] at hs; exact hs)) (v.accepts δ)

private theorem uniqueR (bin : Binary t) {p : Pos G} {a : Offer G} (en : enabled t p a)
    {r s : Reply G} (hr : listed t p a r) (hs : listed t p a s)
    (dir : Word.direction t (p,a,r) = Word.direction t (p,a,s)) : r = s := by
  obtain ⟨_,_,_,only⟩ := bin p a en (Word.direction t (p,a,s))
  exact (only r hr dir).trans (only s hs rfl).symm

def strategy (L : Labeling G) : Eve G := fun _ p => some (L.offer p.1)

theorem wins (bin : Binary t) (v : Valid t q h L) : EveWins t ([],q) h := by
  have inv {w : History G} {p : Pos G} {i : Unit}
      (path : play t L.strategy ([],q) w p i) :
      p = L.pos p.1 ∧ w = L.past p.1 ∧ w.map (Word.direction t) = p.1 := by
    induction path with
    | start => exact ⟨Prod.ext rfl v.root.symm,rfl,rfl⟩
    | @extend w p i a r j _ en off ls _ ih =>
      let d := Word.direction t (p,a,r)
      have next := v.next p.1 d
      have offEq : L.offer p.1 = a := Option.some.inj off
      have ls' := v.listedAt p.1 d
      rw [← ih.1,offEq] at next ls'
      have dir : Word.direction t (p,a,L.reply p.1 d) = d := by
        have addr := congrArg Prod.fst next
        change p.1 ++ [Word.direction t (p,a,L.reply p.1 d)] = p.1 ++ [d] at addr
        simpa using addr
      have er := uniqueR bin en ls ls' dir.symm
      rw [← er] at next
      have addr : (nextPos t p a r).1 = p.1 ++ [d] := rfl
      have edgeEq : L.edge p.1 d = (p,a,r) := by
        unfold edge
        rw [← ih.1,offEq,← er]
      rw [addr,child,edgeEq,List.map_append,ih.2.2,ih.2.1]
      exact ⟨next,rfl,rfl⟩
  refine ⟨L.strategy,?_,?_⟩
  · intro w p i path
    obtain ⟨pos,eq,_⟩ := inv path
    exact ⟨eq.symm ▸ v.safe p.1,L.offer p.1,by have en := v.enabledAt p.1; rwa [← pos] at en,rfl⟩
  · intro π inf
    let δ := fun n => Word.direction t (π n)
    have same : π = L.ray δ := by
      funext n
      obtain ⟨p,i,path⟩ := inf (n+1)
      obtain ⟨_,eq,dirs⟩ := inv path
      have addr : p.1 = pref δ (n+1) := by
        rw [← dirs,List.map_map]; rfl
      rw [addr,past_eq] at eq
      change pref π (n+1) = _ at eq
      rw [pref_succ,pref_succ] at eq
      exact List.singleton_inj.mp (List.append_inj' eq rfl).2
    rw [same]
    exact v.accepts δ

private def unfoldTree {α : Type} (root : α) (next : α → Bool → α) : Addr → α
  | [] => root
  | d::a => next (unfoldTree root next a) d

theorem snocInd {motive : Addr → Prop} (a : Addr) (nil : motive [])
    (snoc : ∀ a d, motive a → motive (a++[d])) : motive a := by
  suffices ∀ b : Addr, motive b.reverse by simpa using this a.reverse
  intro b
  induction b with
  | nil => exact nil
  | cons d a ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem of_win (bin : Binary t) (win : EveWins t ([],q) h) :
    ∃ L, Valid t q h L := by
  obtain ⟨σ,legal,par⟩ := win
  let X := {z : History G × Pos G // play t σ ([],q) z.1 z.2 ()}
  let root : X := ⟨([],([],q)),.start⟩
  let move (x : X) := choose (legal _ _ _ x.property).2
  have good (x : X) : enabled t x.val.2 (move x) ∧ σ x.val.1 x.val.2 = some (move x) :=
    choose_spec (legal _ _ _ x.property).2
  let rep (x : X) (d : Bool) := choose (bin _ _ (good x).1 d)
  have rule (x : X) (d : Bool) :
      listed t x.val.2 (move x) (rep x d) ∧ Word.direction t (x.val.2,move x,rep x d) = d :=
    ⟨(choose_spec (bin _ _ (good x).1 d)).1,(choose_spec (bin _ _ (good x).1 d)).2.1⟩
  let next (x : X) (d : Bool) : X :=
    ⟨(x.val.1 ++ [(x.val.2,move x,rep x d)],nextPos t x.val.2 (move x) (rep x d)),
      .extend x.property (good x).1 (good x).2 (rule x d).1 trivial⟩
  let run (a : Addr) := unfoldTree root next a.reverse
  have step (a : Addr) (d : Bool) : run (a++[d]) = next (run a) d := by
    simp [run,List.reverse_append,unfoldTree]
  let L : Labeling G := ⟨fun a => (run a).val.2.2,fun a => move (run a),fun a => rep (run a)⟩
  have addr (a : Addr) : (run a).val.2.1 = a := by
    induction a using snocInd with
    | nil => rfl
    | snoc a d ih =>
      rw [step]
      change (run a).val.2.1 ++ [Word.direction t ((run a).val.2,move (run a),rep (run a) d)] = _
      rw [ih,(rule _ _).2]
  have pos (a : Addr) : L.pos a = (run a).val.2 := Prod.ext (addr a).symm rfl
  have past (a : Addr) : L.past a = (run a).val.1 := by
    induction a using snocInd with
    | nil => rfl
    | snoc a d ih =>
      rw [child,step,ih,edge,pos]
  refine ⟨L,rfl,?_,?_,?_,?_,?_⟩
  · intro a
    rw [pos]
    exact (good _).1
  · intro a d
    rw [pos]
    exact (rule _ _).1
  · intro a d
    rw [pos,pos,step]
  · intro a
    rw [past]
    exact (legal _ _ _ (run a).property).1
  · intro δ
    apply par
    intro n
    change ∃ p u, play t σ ([],q) (pref (L.ray δ) n) p u
    rw [← past_eq,past]
    exact ⟨_,_,(run _).property⟩

theorem iff_win (bin : Binary t) : (∃ L, Valid t q h L) ↔ EveWins t ([],q) h :=
  ⟨fun ⟨_,v⟩ => wins bin v,of_win bin⟩

end Labeling
end Index.Factor
