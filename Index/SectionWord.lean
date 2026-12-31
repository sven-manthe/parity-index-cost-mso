import Index.SectionGame
import Index.Reset

/-! Transport of the two objectives, including the first modified lower step. -/
namespace Index.HitGame.Section
open Factor

private theorem pull_blocks {α β : Type} {f : α → β} {w : List α}
    {bs : List (List β)} (eq : w.map f = bs.flatten) :
    ∃ cs : List (List α), w = cs.flatten ∧ cs.map (List.map f) = bs := by
  induction bs generalizing w with
  | nil =>
    simp at eq
    exact ⟨[],eq,rfl⟩
  | cons b bs ih =>
    rw [List.flatten_cons] at eq
    obtain ⟨u,v,rfl,hu,hv⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨cs,rfl,rfl⟩ := ih hv
    exact ⟨u :: cs,rfl,by simp [hu]⟩

private theorem pull_attains {α β γ : Type} {f : α → γ} {g : β → γ}
    {u : List α} {v : List β} (eq : u.map f = v.map g) (π : γ → Nat) {p : Nat}
    (h : attains (fun a => π (f a)) u p) :
    attains (fun b => π (g b)) v p := by
  obtain ⟨⟨a,ha,e⟩,le⟩ := h
  constructor
  · have m : f a ∈ v.map g := eq ▸ List.mem_map_of_mem ha
    obtain ⟨b,hb,hb'⟩ := List.mem_map.mp m
    exact ⟨b,hb,(congrArg π hb').trans e⟩
  · intro b hb
    have m : g b ∈ u.map f := eq.symm ▸ List.mem_map_of_mem hb
    obtain ⟨c,hc,hc'⟩ := List.mem_map.mp m
    change π (g b) ≤ p
    rw [← hc']
    exact le c hc

variable {G D : Game} {K d b : Nat} {t : Tree G} {s : Tree D}

def colors (t : Tree G) (a : Step G) := (source t a, target a)

/-- This applies also to the exit pair, whose actual reply generally
differs from the one used to certify safety inside the section. -/
theorem same_pairs {u : History G} {v : History D} (h : Safe t b u)
    (eq : u.map (colors t) = v.map (colors s)) : Safe s b v := by
  intro p e l r bs hp he cut good
  rw [cut,List.map_append,List.map_append,List.map_flatten] at eq
  obtain ⟨w,r',rfl,ew,_⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨l',m,rfl,_,em⟩ := List.map_eq_append_iff.mp ew
  obtain ⟨cs,rfl,ec⟩ := pull_blocks em
  have len := congrArg List.length ec
  simp only [List.length_map] at len
  rw [← len]
  apply h p e l' r' cs hp he rfl
  intro c hc
  have mem : c.map (colors t) ∈ bs.map (List.map (colors s)) :=
    ec ▸ List.mem_map_of_mem hc
  obtain ⟨a,ha,ea⟩ := List.mem_map.mp mem
  exact ⟨pull_attains ea Prod.fst (good a ha).1,pull_attains ea Prod.snd (good a ha).2⟩

theorem parity_of_tail {π : Nat → Step G} {ρ : Nat → Step D} (h : Parity ρ)
    (k : Nat) (eq : ∀ i, target (π (k+i)) = target (ρ i)) : Parity π := by
  obtain ⟨e,he,recurs,n,le⟩ := h
  refine ⟨e,he,?_,k+n,?_⟩
  · intro m
    obtain ⟨i,hi,hit⟩ := recurs m
    exact ⟨k+i,by omega,(eq i).trans hit⟩
  · intro j hj
    rw [show j = k+(j-k) by omega,eq]
    exact le _ (by omega)

def free (w : History G) := ∀ s ∈ w, ¬top s.2.1

theorem lower_free {c : Config G K d} {σ : Eve G} {w x u}
    (p : lower t c σ w x u) : free w := by
  induction p with
  | start => simp [free]
  | extend _ _ offer _ _ ih =>
    intro s hs
    rcases List.mem_append.mp hs with mem|mem
    · exact ih s mem
    · cases List.mem_singleton.mp mem
      exact offer.2

private abbrev short (G : Game) := {G with width := G.width - 1}

private def shorten (a : Step G) : Step (short G) := (a.1,down a.2.1,a.2.2)

private theorem truncate {w : History G} (h : free w) :
    (w.map shorten).map (colors (G := short G) t) = w.map (colors t) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  have e := congrArg (fun o => o.2.val) (up_down (h a ha))
  exact Prod.ext rfl (congrArg (G.lo + ·) e)

def reset (a : Offer G) : Offer G :=
  (a.1,⟨G.width-1, Nat.lt_succ_of_le (Nat.sub_le ..)⟩)

theorem reset_low (hw : 0 < G.width) (a : Offer G) : ¬top (reset a) := by
  change G.width - 1 ≠ G.width
  omega

theorem join_reset (hw : 0 < G.width) (he : (G.lo + G.width)%2 = 0)
    {w v : History G} (hwf : free w) (hvf : free v) (hs : Safe t b w) (hv : Safe t b v)
    (x : Pos G) (a : Offer G) (r : Reply G) :
    Safe t b (w ++ (x,reset a,r) :: v) := by
  let y : Step (short G) := (x,(a.1,Fin.last (G.width-1)),r)
  have hy : target y = G.lo + (G.width-1) := rfl
  have odd : target y % 2 = 1 := by omega
  have left := same_pairs hs (truncate (t := t) hwf).symm
  have right := same_pairs hv (truncate (t := t) hvf).symm
  apply same_pairs (left.join_odd right hy odd)
  rw [List.map_append,List.map_cons,List.map_append,List.map_cons,
    truncate hwf,truncate hvf]
  rfl
end Index.HitGame.Section
