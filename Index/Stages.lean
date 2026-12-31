import Std

/-! The stages of a monotone block operator, without an ordinal dependency.
For ranked x the rank used here denotes the stage *before* first entry.
Its image under P is the entire section stage, including earlier entries. -/
namespace Index.Ranks

variable {α : Type}
abbrev Region (α : Type) := α → Prop
abbrev Operator (α : Type) := Region α → Region α

def Sub (a b : Region α) := ∀ x, a x → b x
def Mono (P : Operator α) := ∀ a b, Sub a b → Sub (P a) (P b)
def union (family : Region (Region α)) : Region α := fun x => ∃ a, family a ∧ a x

theorem Sub.trans {a b c : Region α} (ab : Sub a b) (bc : Sub b c) : Sub a c :=
  fun x hx => bc x (ab x hx)

theorem Sub.antisymm {a b : Region α} (ab : Sub a b) (ba : Sub b a) : a = b :=
  funext fun x => propext ⟨ab x,ba x⟩

/-- The empty family gives the initial stage. -/
inductive Stage (P : Operator α) : Region α → Prop where
  | join (family : Region (Region α)) : (∀ a, family a → Stage P a) →
      Stage P (union family)
  | step {a : Region α} : Stage P a → Stage P (P a)

def ranked (P : Operator α) := union (Stage P)
def rank (P : Operator α) (x : α) := union (fun a => Stage P a ∧ ¬ a x)

def Earlier (P : Operator α) (a b : Region α) :=
  Stage P a ∧ Stage P b ∧ Sub a b ∧ ¬ Sub b a

variable {P : Operator α} {a b : Region α} {x y : α}

theorem ranked_stage : Stage P (ranked P) := .join _ (fun _ h => h)
theorem rank_stage : Stage P (rank P x) := .join _ (fun _ h => h.1)

theorem Stage.grow (ha : Stage P a) (mono : Mono P) : Sub a (P a) := by
  induction ha with
  | step _ ih => exact mono _ _ ih
  | join F _ ih =>
    rintro x ⟨b,hb,hx⟩
    exact mono b (union F) (fun y hy => ⟨b,hb,hy⟩) x (ih b hb x hx)

theorem fixed (mono : Mono P) : ranked P = P (ranked P) :=
  Sub.antisymm (ranked_stage.grow mono) (fun _ h => ⟨_,.step ranked_stage,h⟩)

/-- Every later stage already contains the successor of an earlier one.
This is the discrete step needed for the section construction. -/
theorem Stage.cut (ha : Stage P a) (hb : Stage P b) (mono : Mono P) :
    Sub a b ∨ Sub (P b) a := by
  induction ha generalizing b with
  | join F _ ih =>
    by_cases h : ∀ c, F c → Sub c b
    · left
      rintro x ⟨c,hc,hx⟩
      exact h c hc x hx
    · simp at h
      obtain ⟨c,hc,bad⟩ := h
      exact .inr (fun x hx => ⟨c,hc,(ih c hc hb).resolve_left bad x hx⟩)
  | @step a ha ih =>
    have reverse {b : Region α} (hb : Stage P b) : Sub b a ∨ Sub (P a) b := by
      induction hb with
      | @step c hc _ =>
        rcases ih hc with le|ge
        · exact .inr (mono _ _ le)
        · exact .inl ge
      | join F _ inner =>
        by_cases h : ∀ c, F c → Sub c a
        · left
          rintro x ⟨c,hc,hx⟩
          exact h c hc x hx
        · simp at h
          obtain ⟨c,hc,bad⟩ := h
          exact .inr (fun x hx => ⟨c,hc,(inner c hc).resolve_left bad x hx⟩)
    rcases reverse hb with le|ge
    · exact .inr (mono _ _ le)
    · exact .inl ge

theorem Stage.ordered (ha : Stage P a) (hb : Stage P b) (mono : Mono P) :
    a = b ∨ Earlier P a b ∨ Earlier P b a := by
  by_cases ab : Sub a b
  · by_cases ba : Sub b a
    · exact .inl (ab.antisymm ba)
    exact .inr (.inl ⟨ha,hb,ab,ba⟩)
  · exact .inr (.inr ⟨hb,ha,(hb.grow mono).trans ((ha.cut hb mono).resolve_left ab),ab⟩)

theorem Stage.accessible (ha : Stage P a) (mono : Mono P) : Acc (Earlier P) a := by
  induction ha with
  | @step a ha ih =>
    apply Acc.intro
    rintro b ⟨hb,_,_,bad⟩
    have ba := (hb.cut ha mono).resolve_right bad
    by_cases ab : Sub a b
    · rwa [ba.antisymm ab]
    exact ih.inv ⟨hb,ha,ba,ab⟩
  | join F stages ih =>
    apply Acc.intro
    rintro b ⟨hb,_,_,bad⟩
    have missing : ∃ c, F c ∧ ¬Sub c b := by
      apply Classical.byContradiction
      intro none
      apply bad
      rintro x ⟨c,hc,hx⟩
      exact Classical.byContradiction (fun h => none ⟨c,hc,fun le => h (le x hx)⟩)
    obtain ⟨c,hc,cb⟩ := missing
    have bc := (hb.grow mono).trans (((stages c hc).cut hb mono).resolve_left cb)
    exact (ih c hc).inv ⟨hb,stages c hc,bc,cb⟩

theorem wellFounded (mono : Mono P) : WellFounded (Earlier P) := by
  constructor
  intro a
  by_cases ha : Stage P a
  · exact ha.accessible mono
  · exact .intro _ (fun _ rel => False.elim (ha rel.2.1))

theorem absent : ¬ rank P x x := by
  rintro ⟨_,⟨_,miss⟩,hx⟩
  exact miss hx

/-- A ranked point belongs to the successor of its own rank. -/
theorem enters (mono : Mono P) (hx : ranked P x) : P (rank P x) x := by
  obtain ⟨a,ha,mem⟩ := hx
  induction ha with
  | join F _ ih =>
    obtain ⟨b,hb,hx⟩ := mem
    exact ih b hb hx
  | @step a ha ih =>
    by_cases prev : a x
    · exact ih prev
    exact mono _ _ (fun z hz => ⟨a,⟨ha,prev⟩,hz⟩) x mem

/-- A lower reply retained anywhere in a section has at most its
predecessor rank. It can have entered strictly earlier. -/
theorem in_section (mono : Mono P) (ha : Stage P a) (hy : P a y) :
    ranked P y ∧ (rank P y = a ∨ Earlier P (rank P y) a) := by
  refine ⟨⟨_,.step ha,hy⟩,?_⟩
  have le : Sub (rank P y) a :=
    (rank_stage.cut ha mono).resolve_right (fun ge => absent (ge y hy))
  by_cases back : Sub a (rank P y)
  · exact .inl (le.antisymm back)
  exact .inr ⟨rank_stage,ha,le,back⟩

/-- A hit staying in the predecessor stage strictly decreases the rank. -/
theorem before_section (mono : Mono P) (ha : Stage P a) (hy : a y) :
    ranked P y ∧ Earlier P (rank P y) a := by
  obtain ⟨hr,le⟩ := in_section mono ha (ha.grow mono y hy)
  exact ⟨hr,le.resolve_left (fun eq => absent (eq.symm ▸ hy))⟩

end Index.Ranks
