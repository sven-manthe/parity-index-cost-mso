import Cost.DomainImageMachine

/-! Legal decorated output trees and their decomposition into fixed
side trees and recursive calls. -/
namespace Index.Domain.Encoding.Image
open Factor
open Cost.Prefix.Deactivate (Generator)
variable {l k n : Nat} {M : Map k l} {A : Aut k}

abbrev Piece (l n : Nat) := Addr → Fin l × Cmd l n
def tree (p : Piece l n) : InputTree l := Prod.fst ∘ p
def root (p : Piece l n) := (p []).2
def sub {X : Type} (p : Addr → X) (a : Addr) := fun v => p (a++v)
theorem sub_append {X : Type} (p : Addr → X) (a b : Addr) :
    sub p (a++b) = sub (sub p a) b := by funext v; simp [sub]

def Safe (M : Map k l) (A : Aut k) (p : Piece l A.states) (h : Nat) :=
  ∀ u : Addr, u.length < h → Step M A (p u).2 (p u).1 (p (u++[false])).2 (p (u++[true])).2

def Valid (M : Map k l) (A : Aut k) (c : State l A) (p : Piece l A.states) :=
  root p = c ∧ ∀ h, Safe M A p h

def pr (A : Aut k) (p : Piece l A.states) (a : Addr) := color A (p a).2
def Fair (A : Aut k) (p : Piece l A.states) :=
  ∀ δ : Word.Ray, MaxEven (fun i => pr A p (Odd.pref δ i))

theorem accepts (M : Map k l) (A : Aut k) (t : InputTree l) :
    (image M A).accepts t ↔ ∃ q p, A.initial q ∧ tree p = t ∧
      Valid M A (start M A q) p ∧ Fair A p := by
  constructor
  · rintro ⟨σ,⟨init,step⟩,fair⟩
    obtain ⟨q,h,e⟩ := (initial_iff ..).mp init
    exact ⟨q,fun a => (t a,read M A (σ a)),h,rfl,⟨e,fun _ u _ => step u⟩,fair⟩
  · rintro ⟨q,p,h,rfl,⟨e,safe⟩,fair⟩
    have init : initial M A (p []).2 := (initial_iff ..).mpr ⟨q,h,e⟩
    have step (u) := safe (u.length+1) u (Nat.lt_succ_self _)
    have mem (u : Addr) : (p u).2 ∈ states M A := by
      induction u using Labeling.snocInd with
      | nil => exact init_mem M A init
      | snoc a d ih =>
        cases d
        · exact (step_mem M A ih (step a)).1
        · exact (step_mem M A ih (step a)).2
    obtain ⟨σ,hσ⟩ := Classical.axiomOfChoice (fun u => List.mem_iff_get.mp (mem u))
    change ∀ u, read M A (σ u) = (p u).2 at hσ
    refine ⟨σ,⟨?_,?_⟩,?_⟩
    · simpa only [image,hσ] using init
    · intro u
      simpa only [image,hσ,tree,Function.comp_apply] using step u
    · simpa only [image,hσ,Fair,pr] using fair

def fixed (S : Fixed l) : Piece l n :=
  fun u => (S.tree u,.fixed ⟨S,S.gen.node u⟩)

def pair (a : Fin l) (p q : Piece l n) : Piece l n :=
  graft (a,.branch a (root p) (root q)) p q

def wrap : Stem l → Piece l n → Piece l n
  | [],p => p
  | L::s,p => if L.dir then pair L.label (fixed L.side) (wrap s p)
    else pair L.label (wrap s p) (fixed L.side)

def join (F : Frame l) (p : Bool → Piece l n) :=
  wrap F.stem (pair F.label (wrap (F.arm false) (p (false != F.swap)))
    (wrap (F.arm true) (p (true != F.swap))))

def changeRoot (c : Cmd l n) (p : Piece l n) : Piece l n
  | [] => ((p []).1,c)
  | d::v => p (d::v)

def expand (M : Map k l) (q : Fin n) (a : Fin k) (p : Bool → Piece l n) :=
  changeRoot (.call q) (match stop M a with
    | none => join (M.frame a) p
    | some S => fixed S)

theorem root_wrap (s : Stem l) (p : Piece l n) : root (wrap s p) = stem s (root p) := by
  induction s with
  | nil => rfl
  | cons L s ih =>
    rw [wrap,show stem (L::s) (root p) = layer L (stem s (root p)) by rfl,← ih]
    cases e : L.dir <;> simp [e,layer,root,pair,graft,fixed,beginAt,Generator.node]

theorem root_join (F : Frame l) (p : Bool → Piece l n) :
    root (join F p) = fork F (fun d => root (p d)) := by
  rw [join,root_wrap]
  change stem F.stem (.branch F.label (root (wrap _ _)) (root (wrap _ _))) = _
  rw [root_wrap,root_wrap]; rfl

theorem tree_pair (a : Fin l) (p q : Piece l n) :
    tree (pair a p q) = graft a (tree p) (tree q) := by
  funext u; rcases u with _|⟨_|_,_⟩ <;> rfl

theorem tree_wrap (s : Stem l) (p : Piece l n) :
    tree (wrap s p) = fill s (tree p) := by
  induction s with
  | nil => rfl
  | cons L s ih =>
    rw [wrap,show fill (L::s) (tree p) = L.fill (fill s (tree p)) by rfl,← ih]
    unfold Layer.fill
    split <;> rw [tree_pair] <;> rfl

theorem tree_join (F : Frame l) (p : Bool → Piece l n) :
    tree (join F p) = F.plug (fun d => tree (p d)) := by
  rw [join,tree_wrap,tree_pair,tree_wrap,tree_wrap]; rfl

theorem tree_change (c : Cmd l n) (p : Piece l n) :
    tree (changeRoot c p) = tree p := by funext u; cases u <;> rfl

theorem out_stop (M : Map k l) (a : Fin k) (t : Bool → InputTree l) :
    M.out a t = match stop M a with
      | none => (M.frame a).plug t
      | some S => S.tree := by
  unfold stop Map.out
  cases M.stop with
  | none => rfl
  | some z => rcases z with ⟨z,S⟩; by_cases e : a = z <;> simp [e]

theorem tree_expand (M : Map k l) (q : Fin n) (a : Fin k) (p : Bool → Piece l n) :
    tree (expand M q a p) = M.out a (fun d => tree (p d)) := by
  rw [expand,tree_change,out_stop]
  cases stop M a
  · exact tree_join _ _
  · rfl

variable {p : Piece l A.states} {c : State l A}

theorem fixed_safe (M : Map k l) (A : Aut k) (S : Fixed l) (h : Nat) :
    Safe M A (fixed S) h := by
  intro u _
  simp only [fixed,Step,opens,decide_eq_true_eq,Generator.at_child]
  exact ⟨rfl,trivial,trivial⟩

theorem fixed_unique {S : Fixed l} (ok : Valid M A (beginAt S) p) : p = fixed S := by
  have inv (u) : (p u).2 = .fixed ⟨S,S.gen.node u⟩ := by
    induction u using Labeling.snocInd with
    | nil => exact ok.1
    | snoc u d ih =>
      have step := ok.2 _ u (Nat.lt_succ_self _)
      rw [ih] at step
      simp only [Step,opens,decide_eq_true_eq] at step
      rw [Generator.at_child]
      cases d
      · exact step.2.1
      · exact step.2.2
  funext u
  have step := ok.2 _ u (Nat.lt_succ_self _)
  rw [inv] at step
  simp only [Step,opens,decide_eq_true_eq] at step
  exact Prod.ext step.1 (inv u)

theorem sub_safe (safe : ∀ h, Safe M A p h) (d : Bool) (h : Nat) :
    Safe M A (sub p [d]) h := by
  intro u _
  exact safe _ (d::u) (Nat.lt_succ_self _)

theorem unpair {a : Fin l} {x y : State l A} (ok : Valid M A (.branch a x y) p) :
    ∃ r s, Valid M A x r ∧ Valid M A y s ∧ p = pair a r s := by
  have step := ok.2 1 [] (by decide)
  have e := ok.1
  unfold root at e
  rw [e] at step
  simp only [Step,opens,decide_eq_true_eq] at step
  refine ⟨sub p [false],sub p [true],⟨step.2.1,sub_safe ok.2 _⟩,⟨step.2.2,sub_safe ok.2 _⟩,?_⟩
  funext u
  rcases u with _|⟨_|_,_⟩
  · have xeq : (p [false]).2 = x := step.2.1
    have yeq : (p [true]).2 = y := step.2.2
    exact Prod.ext step.1 (by simpa only [pair,graft,root,sub,List.append_nil,xeq,yeq] using e)
  · rfl
  · rfl

theorem unwrap {s : Stem l} (ok : Valid M A (stem s c) p) :
    ∃ r, Valid M A c r ∧ p = wrap s r := by
  induction s generalizing p with
  | nil => exact ⟨p,ok,rfl⟩
  | cons L s ih =>
    change Valid M A (layer L (stem s c)) p at ok
    simp only [wrap]; unfold layer at ok
    split at ok
    next h =>
      obtain ⟨x,y,a,b,rfl⟩ := unpair ok
      obtain ⟨r,hr,rfl⟩ := ih b
      exact ⟨r,hr,by rw [fixed_unique a,ite_eq_left h]⟩
    next h =>
      obtain ⟨x,y,a,b,rfl⟩ := unpair ok
      obtain ⟨r,hr,rfl⟩ := ih a
      exact ⟨r,hr,by rw [fixed_unique b,ite_eq_right h]⟩

end Index.Domain.Encoding.Image
