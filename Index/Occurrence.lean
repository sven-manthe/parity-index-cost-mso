import Index.Section
import Index.Track

/-!
An occurrence retains its actual parent. The selector compares the
first-entry rank of its configuration and then the raw tuple, in
lexicographic order. Neither component is charged as private memory.
-/
namespace Index.HitGame.Section
open Factor Selection Ranks

inductive Occ (G : Game) (K d : Nat) where
  | seed (c : Config G K d)
  | child (x : Occ G K d) (c : Config G K d) (hit : Bool)

variable {G : Game} {K d h b : Nat} {t : Tree G}

namespace Occ

def cfg : Occ G K d → Config G K d
  | seed c => c
  | child _ c _ => c

def parent : Occ G K d → Option (Occ G K d)
  | seed _ => none
  | child x _ _ => some x

end Occ

def arena (t : Tree G) (b K d h : Nat) : Arena (Occ G K d) where
  state x := (atPos x.cfg).2.val
  raw x := x.cfg.raw.val
  parent := Occ.parent
  K := K
  d := d
  h := h
  R := Family G K d × Nat
  base := (ranked (losing t b),0)
  stamp x := (rank (losing t b) x.cfg,x.cfg.raw.val)
  lt := Prod.Lex (Earlier (losing t b)) Nat.lt
  wf := (Prod.lex ⟨_,Ranks.wellFounded (monotone t b)⟩ Nat.lt_wfRel).wf
  trans := by
    intro i j k h₁ h₂
    cases h₁ with
    | left _ _ a =>
      cases h₂ with
      | left _ _ e =>
        exact .left _ _ ⟨a.1,e.2.1,a.2.2.1.trans e.2.2.1,
          fun back => a.2.2.2 (e.2.2.1.trans back)⟩
      | right _ _ => exact .left _ _ a
    | right _ a =>
      cases h₂ with
      | left _ _ e => exact .left _ _ e
      | right _ e => exact .right _ (Nat.lt_trans a e)
  total := by
    intro x y
    rcases (rank_stage (x := x.cfg)).ordered (rank_stage (x := y.cfg)) (monotone t b)
      with eq | less | more
    · rw [eq]
      rcases Nat.lt_trichotomy x.cfg.raw.val y.cfg.raw.val with l | e | g
      · exact .inr (.inl (.right _ l))
      · exact .inl (Prod.ext rfl e)
      · exact .inr (.inr (.right _ g))
    · exact .inr (.inl (.left _ _ less))
    · exact .inr (.inr (.left _ _ more))
  same eq := congrArg Prod.snd eq

def eligible (t : Tree G) (b h : Nat) (a : List Bool) (x : Occ G K d) :=
  x.cfg.pos.1 = a ∧ ranked (losing t b) x.cfg ∧ (arena t b K d h).legal x

variable {x : Occ G K d} {c : Config G K d}

theorem eligible_seed (h : Nat) (rk : ranked (losing t b) c) :
    eligible t b h c.pos.1 (.seed c) := by
  refine ⟨rfl,rk,c.raw.isLt,?_⟩
  intro y p
  contradiction

theorem stamp_hit (h : Nat) (x : Occ G K d) (c : Config G K d)
    (lt : Earlier (losing t b) (rank (losing t b) c) (rank (losing t b) x.cfg)) :
    (arena t b K d h).lt ((arena t b K d h).stamp (.child x c true))
      ((arena t b K d h).stamp x) :=
  Prod.Lex.left _ _ lt

theorem eligible_blank (h : Nat) (raw : c.raw = x.cfg.raw)
    (kept : losing t b (rank (losing t b) x.cfg) c) :
    eligible t b h c.pos.1 (.child x c false) := by
  obtain ⟨rk,le⟩ := in_section (monotone t b) rank_stage kept
  refine ⟨rfl,rk,c.raw.isLt,?_⟩
  intro y p
  have eq : x = y := Option.some.inj p
  subst y
  rcases le with eq | drop
  · exact .inl (Prod.ext eq (congrArg Fin.val raw))
  · exact .inr (Prod.Lex.left _ _ drop)

theorem eligible_hit (h : Nat) (rk : ranked (losing t b) c)
    (lt : Earlier (losing t b) (rank (losing t b) c) (rank (losing t b) x.cfg)) :
    eligible t b h c.pos.1 (.child x c true) := by
  refine ⟨rfl,rk,c.raw.isLt,?_⟩
  intro y p
  have eq : x = y := Option.some.inj p
  subst y
  exact .inr (stamp_hit h x c lt)

theorem arena_width (h : Nat) (D : Batch (Occ G K d)) :
    (arena t b K d h).width D (count G) :=
  ⟨List.range (count G),by simp,fun x _ => List.mem_range.mpr (atPos x.cfg).2.isLt⟩

private theorem configurations (a : List Bool) :
    Arena.covered (fun c : Config G K d => c.pos.1 = a) := by
  refine ⟨(List.finRange (K^d)).flatMap fun z =>
    (List.finRange (count G)).map fun q => config (G := G) z (a,q),?_⟩
  intro c addr
  apply List.mem_flatMap.mpr
  refine ⟨c.raw,List.mem_finRange _,List.mem_map.mpr ⟨(atPos c).2,List.mem_finRange _,?_⟩⟩
  rw [← addr]
  exact config_place c.raw c.pos c.pending

/-- At one address, seeds and all possible one-step descendants of
the finite live pool form a finite cover. Filtering by eligibility
does not require enumerating possible ordinal ranks. -/
theorem eligible_covered (t : Tree G) (b h : Nat) (a : List Bool)
    {p : Pool (Occ G K d)} (hp : Arena.covered (fun x => p x > 0)) :
    Arena.covered (fun y : Occ G K d =>
      eligible t b h a y ∧ ∀ x, y.parent = some x → p x > 0) := by
  obtain ⟨xs,live⟩ := hp
  obtain ⟨cs,mem⟩ := configurations (G := G) (K := K) (d := d) a
  refine ⟨cs.flatMap (fun c => Occ.seed c ::
    xs.flatMap (fun x => [Occ.child x c false,Occ.child x c true])),?_⟩
  rintro y ⟨hy,par⟩
  apply List.mem_flatMap.mpr
  refine ⟨y.cfg,mem y.cfg hy.1,?_⟩
  cases y with
  | seed c => exact List.mem_cons_self
  | child x c hit =>
    apply List.mem_cons.mpr
    right
    apply List.mem_flatMap.mpr
    exact ⟨x,live x (par x rfl),by cases hit <;> simp [Occ.cfg]⟩

end Index.HitGame.Section
