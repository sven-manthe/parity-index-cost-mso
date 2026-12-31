import Cost.OpenBlocks
import Cost.Reverse

/-! Composition on the same scoped free variables. At an existential
block the bounds are chosen before the input and the witnesses. -/
namespace Cost.Computation
open Index Index.Factor Syntax Syntax.Four
variable {x y z u : Nat}

def Equivalent (p q : Formula Empty x) :=
  (∀ b, ∃ k, ∀ X, sat p b X → sat q k X) ∧ (∀ b, ∃ k, ∀ X, sat q b X → sat p k X)

def encode (a : Block x) : (letters x).Id :=
  letI : DecidableEq (Block x) := Listing.decFunc (.fin _)
  (letters x).code a

def readInput (a : Block x) (i : (letters x).Id) := decide (encode a = i)

theorem readInput_codes (X : Sets x) :
    Reverse.Codes readInput X (encode ∘ X) := fun _ _ => decide_eq_true_iff

theorem tracks_encode (X : Sets x) : tracks (encode ∘ X) = X := by
  funext v
  exact Listing.read_code _ _

def shorten (y z u : Nat) (r : Formula Empty (x+y+z+u)) : Formula Empty x :=
  Reverse.sFormula (machineS (blockMat y z u r)) readInput

private theorem s_spec (S : STree (letters x).elems.length) (X : Sets x) (k : Nat) :
    sat (Reverse.sFormula S readInput) k X ↔ ¬ S.high (encode ∘ X) k :=
  Reverse.sFormula_iff S readInput (readInput_codes X) k

private theorem viaS (p : Formula Empty x) (S : STree (letters x).elems.length)
    (u d : Nat → Nat)
    (up : ∀ t b, sat p b (tracks t) → ¬ S.high t (u b))
    (down : ∀ t k, ¬ S.high t k → sat p (d k) (tracks t)) :
    Equivalent p (Reverse.sFormula S readInput) := by
  refine ⟨fun b => ⟨u b,?_⟩,fun k => ⟨d k,?_⟩⟩
  · intro X h
    apply (s_spec S X _).mpr
    apply up
    rwa [tracks_encode]
  · intro X h
    have low := down _ _ ((s_spec S X _).mp h)
    rwa [tracks_encode] at low

theorem shorten_iff (r : Formula Empty (x+y+z+u)) (ok : Blocks.flat r = true) :
    Blocks.InOrder [false,true] (shorten y z u r) ∧
      Equivalent (tailFormula y z u r) (shorten y z u r) := by
  let m := blockMat y z u r
  exact ⟨Reverse.sFormula_order (machineS m) readInput,
    viaS _ (machineS m) (toS m) (corrected m)
      (sat_to_S (x := x) (y := y) (z := z) (u := u) (r := r) ok)
      (S_to_sat (x := x) (y := y) (z := z) (u := u) (r := r) ok)⟩

theorem AEA_to_AE (p : Formula Empty x) (h : Blocks.InOrder [false,true,false] p) :
    ∃ q, Blocks.InOrder [false,true] q ∧ Equivalent p q := by
  obtain ⟨y,a,rfl,z,c,rfl,u,r,rfl,ok⟩ := h
  exact ⟨_,shorten_iff (x := x) (y := y) (z := z) (u := u) r ok⟩

private def extend (X : Sets x) (Y : Sets y) : Sets (x+y) :=
  fun v i => Blocks.add (env X) Y v (.inr i)

private theorem add_env (X : Sets x) (Y : Sets y) :
    Blocks.add (env X) Y = env (extend X Y) := by
  funext v i
  cases i with
  | inl a => exact nomatch a
  | inr i => rfl

theorem EAEA_to_EAE (p : Formula Empty x) (h : Blocks.InOrder [true,false,true,false] p) :
    ∃ q, Blocks.InOrder [true,false,true] q ∧ Equivalent p q := by
  obtain ⟨y,a,rfl,ord⟩ := h
  obtain ⟨q,hq,up,down⟩ := AEA_to_AE a ord
  refine ⟨Blocks.wrap true y q,⟨y,q,rfl,hq⟩,?_,?_⟩
  · intro b
    obtain ⟨k,g⟩ := up b
    refine ⟨k,fun X h => ?_⟩
    simp only [sat,Blocks.some_iff,add_env] at h ⊢
    obtain ⟨Y,hy⟩ := h
    exact ⟨Y,g _ hy⟩
  · intro k
    obtain ⟨b,g⟩ := down k
    refine ⟨b,fun X h => ?_⟩
    simp only [sat,Blocks.some_iff,add_env] at h ⊢
    obtain ⟨Y,hy⟩ := h
    exact ⟨Y,g _ hy⟩

end Cost.Computation
