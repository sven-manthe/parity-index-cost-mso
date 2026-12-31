import Index.SectionLoss
import Index.Dispatch
import Index.Progress

/-!
Applying lower spoiling to the finite sections and using the resulting
tables on an actual play. The slot construction must provide the routing
comparisons, layers, and the prescribed actual transitions.
-/
namespace Index.HitGame.Section
open Factor Ranks

variable {G : Game} {K d b h m : Nat} {t : Tree G}

abbrev Id (G : Game) (K d : Nat) := Family G K d × Fin (K^d)

def idOf (t : Tree G) (b : Nat) (c : Config G K d) : Id G K d :=
  (rank (losing t b) c,c.raw)

def atPos (c : Config G K d) : Pos (game G) := place c.pos c.pending

/-- All sections can independently use the same private labels.
In the singleton case only initialization is needed. -/
structure Tables (t : Tree G) (b h m K d : Nat) where
  init : Id G K d → Pos (game G) → Fin m
  lookup : Id G K d → Table (game G) m
  legal : 0 < G.width → ∀ e, Legal (tree t b e.1 e.2) (lookup e)
  bad : 0 < G.width → ∀ (e : Id G K d) (c : Config G K d),
    c.raw = e.2 → losing t b e.1 c →
      Spoils (tree t b e.1 e.2) (lookup e) (init e (atPos c)) (atPos c) h

/-- One appeal to the lower induction hypothesis for each annotated tree.
The empty lower interval requires no induction hypothesis. -/
theorem obtain_tables (he : (G.lo+G.width)%2 = 0)
    (base : G.width = 0 → 0 < m)
    (ih : 0 < G.width → ∀ s : Tree (game G),
      ∃ (init : Pos (game G) → Fin m) (T : Table (game G) m), Legal s T ∧
        ∀ x, ¬ EveWins s x b → Spoils s T (init x) x h) :
    Nonempty (Tables t b h m K d) := by
  by_cases hw : 0 < G.width
  · let choose (e : Id G K d) := ih hw (tree t b e.1 e.2)
    let init e := Classical.choose (choose e)
    let T e := Classical.choose (Classical.choose_spec (choose e))
    have spec (e) : Legal (tree t b e.1 e.2) (T e) ∧
        ∀ x, ¬ EveWins (tree t b e.1 e.2) x b →
          Spoils (tree t b e.1 e.2) (T e) (init e x) x h :=
      Classical.choose_spec (Classical.choose_spec (choose e))
    refine ⟨⟨init,T,fun _ e => (spec e).1,?_⟩⟩
    intro _ e c raw bad
    apply (spec e).2
    rw [← raw]
    exact no_win hw he bad
  · exact ⟨⟨fun _ _ => ⟨0,base (by omega)⟩,fun _ _ _ _ => none,
      fun h => False.elim (hw h),fun h => False.elim (hw h)⟩⟩

namespace Tables

variable (T : Tables t b h m K d)

def initial (c : Config G K d) := T.init (idOf t b c) (atPos c)

def answer (c : Config G K d) (i : Fin m) (a : Offer G) :=
  T.lookup (idOf t b c) (atPos c) i (down a)

private theorem width {a : Offer G} (hl : ¬top a) : 0 < G.width := by
  have := a.2.isLt
  unfold top at hl
  omega

/-- The lower table supplies both a real reply and the outgoing private
label. Its exact destination is in the current section, even if its own
first entry was earlier. -/
theorem reply (he : (G.lo+G.width)%2 = 0) {c : Config G K d}
    (rk : ranked (losing t b) c) (i : Fin m) {a : Offer G}
    (en : enabled t c.pos a) (hl : ¬top a) :
    ∃ r j, listed t c.pos a r ∧
      losing t b (rank (losing t b) c) (advance t c.raw c.pos c.pending a r) ∧
      T.answer c i a = some (r,j) := by
  have bad := enters (monotone t b) rk
  obtain ⟨s,hs,kept⟩ := retained (width hl) he bad a en
  let e := idOf t b c
  have en' : enabled (tree t b e.1 e.2) (atPos c) (down a) := by
    rw [atPos,enabled_iff,up_down hl]
    exact ⟨bad,en⟩
  have hr' : listed (tree t b e.1 e.2) (atPos c) (down a) s := by
    rw [atPos,listed_iff,up_down hl]
    exact ⟨hs,kept⟩
  obtain ⟨r,j,hr,eq⟩ := T.legal (width hl) e _ i _ en' ⟨s,hr'⟩
  erw [atPos,listed_iff,up_down hl] at hr
  exact ⟨r,j,hr.1,hr.2,eq⟩

variable {π : Nat → Step G} {c : Nat → Config G K d} {mem : Nat → Fin m}

private def translate (c : Config G K d) (s : Step G) : Step (game G) :=
  (atPos c,down s.2.1,s.2.2)

private theorem pair_eq (e : Id G K d) {x : Config G K d} {s : Step G}
    (pos : s.1 = x.pos) (hl : ¬top s.2.1) :
    colors (tree t b e.1 e.2) (translate x s) = colors t s := by
  have eq : project (translate x s) = s := by
    rw [translate,atPos,project_place,up_down hl,← pos]
  exact Prod.ext ((src_eq t b e.1 e.2 _).trans (congrArg (source t) eq))
    (congrArg target eq)

/-- Play on an exact lower suffix, beginning with the prescribed
initialization. Equality of section identifiers does not require the
slot to remain unchanged. -/
theorem reject (even : (G.lo+G.width)%2 = 0) (rk : ∀ i, ranked (losing t b) (c i))
    (same : ∀ i, idOf t b (c i) = idOf t b (c 0))
    (start : mem 0 = T.initial (c 0))
    (pos : ∀ i, (π i).1 = (c i).pos)
    (en : ∀ i, enabled t (c i).pos (π i).2.1)
    (low : ∀ i, ¬top (π i).2.1)
    (dest : ∀ i, c (i+1) =
      advance t (c i).raw (c i).pos (c i).pending (π i).2.1 (π i).2.2)
    (used : ∀ i, T.answer (c i) (mem i) (π i).2.1 = some ((π i).2.2,mem (i+1)))
    (safe : ∀ n, Safe t h ((List.range n).map π)) :
    ¬Parity π := by
  let e := idOf t b (c 0)
  let s := tree t b e.1 e.2
  let ρ (i : Nat) := translate (c i) (π i)
  have he (i : Nat) : idOf t b (c i) = e := same i
  have loss (i : Nat) : losing t b e.1 (c i) := by
    rw [← he i]
    exact enters (monotone t b) (rk i)
  have E (i : Nat) : enabled s (atPos (c i)) (down (π i).2.1) := by
    rw [show s = tree t b e.1 e.2 from rfl,atPos,enabled_iff,up_down (low i)]
    have raw : (c i).raw = e.2 := congrArg Prod.snd (he i)
    rw [← raw]
    exact ⟨loss i,en i⟩
  have L (i : Nat) : listed s (atPos (c i)) (down (π i).2.1) (π i).2.2 := by
    obtain ⟨r,j,hr,ret,eq⟩ := T.reply even (rk i) (mem i) (en i) (low i)
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans (used i)))
    unfold s
    rw [atPos,listed_iff,up_down (low i),← he i]
    exact ⟨hr,ret⟩
  have paths (n : Nat) :
      follows s (T.lookup e) (atPos (c 0)) (T.init e (atPos (c 0)))
        ((List.range n).map ρ) (atPos (c n)) (mem n) := by
    induction n with
    | zero =>
      rw [start]
      exact .start
    | succ n ih =>
      have next : atPos (c (n+1)) = nextPos s (atPos (c n)) (down (π n).2.1) (π n).2.2 := by
        unfold s
        rw [atPos,atPos,next_eq,up_down (low n),dest n]
        rfl
      have use := used n
      unfold answer at use
      rw [he] at use
      rw [next,List.range_succ,List.map_append]
      exact .extend ih (E n) trivial (L n) use
  have bad := T.bad (width (low 0)) e (c 0) rfl (loss 0)
  have eq (i : Nat) : colors t (π i) = colors s (ρ i) :=
    (pair_eq (t := t) (b := b) e (pos i) (low i)).symm
  intro par
  apply bad.2 ρ (fun n => ⟨_,_,paths n⟩)
  · intro n
    apply same_pairs (safe n)
    rw [List.map_map,List.map_map]
    exact List.map_congr_left (fun i _ => eq i)
  · exact parity_of_tail par 0
      (fun i => by rw [Nat.zero_add]; exact congrArg Prod.snd (eq i).symm)

private theorem safe_suffix (safe : ∀ n, Safe t h ((List.range n).map π)) (n k : Nat) :
    Safe t h ((List.range k).map (fun i => π (n+i))) := by
  have p := safe (n+k)
  rw [List.range_add,List.map_append,List.map_map] at p
  exact p.tail

private theorem parity_suffix (p : Parity π) (n : Nat) : Parity (fun i => π (n+i)) := by
  obtain ⟨e,he,recurs,m,le⟩ := p
  refine ⟨e,he,?_,m,fun i hi => le (n+i) (by omega)⟩
  intro k
  obtain ⟨i,hi,hit⟩ := recurs (n+k)
  refine ⟨i-n,by omega,?_⟩
  change target (π (n+(i-n))) = e
  rw [show n+(i-n) = i by omega]
  exact hit

open Selection
variable {v j : Nat} {faithful : Nat → Prop} {returned : Nat → Fin m}

/-- A routed path using these section tables cannot witness a safe
accepting play. The comparison and layer hypotheses come from the slot
construction. Only exact blank updates need preserve the entire config. -/
theorem reject_path (even : (G.lo+G.width)%2 = 0)
    (digits : G.colors/2 ≤ d) (room : v+h+v < K) (le : j*h ≤ v)
    (rk : ∀ i, ranked (losing t b) (c i))
    (pos : ∀ i, (π i).1 = (c i).pos)
    (en : ∀ i, enabled t (c i).pos (π i).2.1)
    (init : Round.Routes K v d 0 (c 0).raw.val)
    (route : ∀ i, Round.innerAt K v d (Block.stream t π) (fun n => (c n).raw.val) i)
    (layers : Layers K d h (fun n => (c n).raw.val)
      (Block.stream t π) (Block.atHit π) faithful j)
    (preserve : ∀ i, faithful i → idOf t b (c (i+1)) = idOf t b (c i))
    (exactBlank : ∀ i, ¬Block.atHit π i → faithful i → c (i+1) =
      advance t (c i).raw (c i).pos (c i).pending (π i).2.1 (π i).2.2)
    (start : mem 0 = T.initial (c 0))
    (used : ∀ i, ¬Block.atHit π i →
      T.answer (c i) (mem i) (π i).2.1 = some ((π i).2.2,returned i))
    (policy : ∀ i, let keep := ¬Block.atHit π i ∧ faithful i
                   (keep → mem (i+1) = returned i) ∧
                   (¬keep → mem (i+1) = T.initial (c (i+1))))
    (safe : ∀ n, Safe t h ((List.range n).map π)) : ¬Parity π := by
  have low (i : Nat) (quiet : ¬Block.atHit π i) : ¬top (π i).2.1 := by
    simpa [Block.atHit,Block.topHit,target,top] using quiet
  obtain ⟨_,stable⟩ := play_tail even digits safe room le init route layers
  obtain ⟨n,initial,keep⟩ := last_initialization
    (fun i => idOf t b (c i)) mem (fun i => T.initial (c i)) returned stable preserve start policy
  have stays (i : Nat) := keep (n+i) (Nat.le_add_right ..)
  intro par
  apply T.reject (c := fun i => c (n+i)) (π := fun i => π (n+i)) (mem := fun i => mem (n+i))
    even (fun i => rk _) (fun i => (stays i).2.2.1) initial
    (fun _ => pos _) (fun _ => en _) (fun i => low _ (stays i).1)
    (fun i => exactBlank _ (stays i).1 (stays i).2.1) _ (safe_suffix safe n)
    (parity_suffix par n)
  intro i
  simp only [← Nat.add_assoc,(stays i).2.2.2]
  exact used _ (stays i).1

end Tables
end Index.HitGame.Section
