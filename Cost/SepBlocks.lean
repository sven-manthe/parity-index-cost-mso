import Cost.SepSpec

/-! The starts of adjacent nonempty factors on a history.
Only the list of strict ancestors is used, independently of legality. -/
namespace Cost.Sep
open Index Index.Factor

namespace Segments
variable {G : Index.Factor.Game} {y : Addr} {L : Labeling G}

abbrev atNode (z : Step G) := z.1.1
abbrev before (u v : Addr) := u <+: v ∧ u.length < v.length

theorem onPath (L : Labeling G) (y : Addr) :
    (L.past y).Pairwise (fun z w => before (atNode z) (atNode w)) ∧
    (∀ v, before v y ↔ ∃ z ∈ L.past y, atNode z = v) ∧
    (∀ z ∈ L.past y, z.1.2 = L.state (atNode z) ∧ z.2.1 = L.offer (atNode z)) := by
  rw [← List.reverse_reverse y]
  generalize y.reverse = xs
  induction xs with
  | nil => simp [Labeling.past,Labeling.rev,before]
  | cons d xs ih =>
    rw [List.reverse_cons,Labeling.child]
    obtain ⟨chain,vis,data⟩ := ih
    let x := xs.reverse
    have low : before x (x ++ [d]) := ⟨List.prefix_append ..,by simp⟩
    refine ⟨List.pairwise_append.mpr ⟨chain,by simp,?_⟩,?_,?_⟩
    · intro z hz w hw
      obtain rfl := List.mem_singleton.mp hw
      exact (vis _).mpr ⟨z,hz,rfl⟩
    · intro v
      constructor
      · intro hv
        have le : v.length ≤ x.length := Nat.le_of_lt_succ (by
          simpa [x] using hv.2)
        by_cases eq : v = x
        · exact ⟨L.edge x d,by simp [x],eq.symm⟩
        have lt : before v x := by
          rcases List.prefix_or_prefix_of_prefix hv.1 low.1 with h|h
          · exact ⟨h,Nat.lt_of_not_ge (fun ge => eq (h.eq_of_length_le ge))⟩
          · exact False.elim (eq (h.eq_of_length_le le).symm)
        obtain ⟨z,hz,addr⟩ := (vis v).mp lt
        exact ⟨z,List.mem_append_left _ hz,addr⟩
      · rintro ⟨z,hz,rfl⟩
        rcases List.mem_append.mp hz with h|h
        · have hv := (vis _).mpr ⟨z,h,rfl⟩
          exact ⟨hv.1.trans low.1,Nat.lt_trans hv.2 low.2⟩
        · obtain rfl := List.mem_singleton.mp h
          exact low
    · intro z hz
      rcases List.mem_append.mp hz with h|h
      · exact data z h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨rfl,rfl⟩

/-- Truncate the history at the endpoint just after the selected factors. -/
theorem endpoint {w r : History G} (h : L.past y = w ++ r) :
    ∃ x, L.past x = w := by
  rw [← List.reverse_reverse y] at h
  generalize y.reverse = xs at h
  induction xs generalizing r with
  | nil =>
    have : [] = w ++ r := h
    exact ⟨[],(List.append_eq_nil_iff.mp this.symm).1.symm⟩
  | cons d xs ih =>
    rw [List.reverse_cons,Labeling.child] at h
    rcases List.append_eq_append_iff.mp h with ⟨as,pre,post⟩|⟨bs,pre,_⟩
    · cases r with
      | nil => exact ⟨xs.reverse ++ [d],by simpa [Labeling.child] using h⟩
      | cons a r =>
        have len := congrArg List.length post
        simp at len
        have nil : as = [] := List.length_eq_zero_iff.mp (by omega)
        exact ⟨xs.reverse,by simp [pre,nil]⟩
    · exact ih pre

abbrev Block (G : Index.Factor.Game) := Step G × History G
def word (B : Block G) := B.1 :: B.2
def start (B : Block G) := atNode B.1
def join (bs : List (Block G)) := (bs.map word).flatten

theorem starts (bs : List (Block G)) :
    (bs.map start).Sublist ((join bs).map atNode) := by
  induction bs with
  | nil => exact .slnil
  | cons B bs ih =>
    simp only [join,List.map_cons,List.flatten_cons,word,List.cons_append,
      List.map_append] at *
    exact .cons_cons _ (ih.trans (List.sublist_append_right ..))

/-- Scanning right to left, a mark closes the unassigned prefix into a block. -/
theorem partition (U : Addr → Bool) (w : History G) :
    ∃ l bs, w = l ++ join bs ∧
      ∀ u, u ∈ bs.map start ↔ U u = true ∧ ∃ z ∈ w, atNode z = u := by
  induction w with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons z w ih =>
    obtain ⟨l,bs,h,starts⟩ := ih
    by_cases hz : U (atNode z) = true
    · refine ⟨[],(z,l)::bs,congrArg (List.cons z) h,?_⟩
      intro u
      rw [List.map_cons,List.mem_cons,starts]
      simp only [List.mem_cons,exists_eq_or_imp,start]
      by_cases eq : u = atNode z
      · simp [eq,hz]
      · simp [eq,Ne.symm eq]
    · refine ⟨z::l,bs,congrArg (List.cons z) h,?_⟩
      intro u
      rw [starts]
      by_cases eq : u = atNode z
      · simp [eq,hz]
      · simp [Ne.symm eq]

variable {l : History G} {bs : List (Block G)} {U : Addr → Bool}

/-- A start sees exactly its own block, stopping before the next start or the endpoint. -/
theorem interval (h : L.past y = l ++ join bs)
    (marks : ∀ u, U u = true ↔ u ∈ bs.map start)
    (B : Block G) (mem : B ∈ bs) :
    before (start B) y ∧
    ∀ v, before v y ∧ segment U (start B) v ↔ ∃ z ∈ word B, atNode z = v := by
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp mem
  have split : L.past y = (l ++ join pre) ++ (word B ++ join post) := by
    simp [h,join]
  obtain ⟨chain,vis,_⟩ := onPath L y
  rw [split] at chain vis
  obtain ⟨_,chain,left⟩ := List.pairwise_append.mp chain
  obtain ⟨inside,_,right⟩ := List.pairwise_append.mp chain
  have head : B.1 ∈ word B := List.mem_cons_self
  have inPath (z) (hz : z ∈ word B) : before (atNode z) y :=
    (vis _).mpr ⟨z,List.mem_append_right _ (List.mem_append_left _ hz),rfl⟩
  refine ⟨inPath _ head,?_⟩
  intro v
  constructor
  · rintro ⟨path,lo,cut⟩
    obtain ⟨z,hz,rfl⟩ := (vis v).mp path
    rcases List.mem_append.mp hz with earlier|this
    · have lt := (left z earlier _ (List.mem_append_left _ head)).2
      exact False.elim (Nat.not_le_of_lt lt lo.length_le)
    rcases List.mem_append.mp this with here|later
    · exact ⟨z,here,rfl⟩
    cases post with
    | nil => simp [join] at later
    | cons C cs =>
      have first : C.1 ∈ join (C::cs) := by simp [join,word]
      have mark : U (start C) = true := (marks _).mpr (by simp)
      apply False.elim
      apply cut _ mark (right _ head _ first)
      have ord := (List.pairwise_append.mp chain).2.1
      change z ∈ C.1 :: (C.2 ++ join cs) at later
      rcases List.mem_cons.mp later with rfl|later
      · exact List.prefix_refl _
      · exact ((List.pairwise_cons.mp ord).1 _ later).1
  · rintro ⟨z,hz,rfl⟩
    refine ⟨inPath _ hz,?_,?_⟩
    · rcases List.mem_cons.mp hz with rfl|hz
      · exact List.prefix_refl _
      · exact ((List.pairwise_cons.mp inside).1 _ hz).1
    · intro x hx low high
      have m := (marks _).mp hx
      rw [List.map_append,List.map_cons,List.mem_append,List.mem_cons] at m
      rcases m with m|rfl|m
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ((starts pre).subset m)
        have lt := left w (List.mem_append_right _ hw) _ (List.mem_append_left _ head)
        exact Nat.lt_asymm lt.2 low.2
      · exact Nat.lt_irrefl _ low.2
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ((starts post).subset m)
        exact Nat.not_le_of_lt (right _ hz _ hw).2 high.length_le

theorem maxima (h : L.past y = l ++ join bs)
    (marks : ∀ u, U u = true ↔ u ∈ bs.map start)
    (B : Block G) (mem : B ∈ bs)
    (f : Addr → Nat) (φ : Step G → Nat) (p : Nat)
    (agree : ∀ z ∈ L.past y, φ z = f (atNode z)) :
    Peak U y (start B) f p ↔ attains φ (word B) p := by
  have eq (z) (hz : z ∈ word B) : φ z = f (atNode z) := by
    apply agree
    rw [h]
    exact List.mem_append_right _ (List.mem_flatten.mpr
      ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,hz⟩)
  have region := (interval h marks B mem).2
  constructor
  · rintro ⟨⟨v,hv,seg,hit⟩,upper⟩
    obtain ⟨z,hz,rfl⟩ := (region v).mp ⟨hv,seg⟩
    refine ⟨⟨z,hz,(eq z hz).trans hit⟩,?_⟩
    intro w hw
    obtain ⟨hv,seg⟩ := (region _).mpr ⟨w,hw,rfl⟩
    rw [eq w hw]
    exact upper _ hv seg
  · rintro ⟨⟨z,hz,hit⟩,upper⟩
    obtain ⟨hv,seg⟩ := (region _).mpr ⟨z,hz,rfl⟩
    refine ⟨⟨_,hv,seg,(eq z hz).symm.trans hit⟩,?_⟩
    intro v hv seg
    obtain ⟨w,hw,rfl⟩ := (region v).mp ⟨hv,seg⟩
    rw [← eq w hw]
    exact upper _ hw

theorem check (t : Tree G) (h : L.past y = l ++ join bs)
    (marks : ∀ u, U u = true ↔ u ∈ bs.map start)
    (p e : Nat) :
    (∀ u, U u = true → before u y ∧
      Peak U y u (fun v => (G.source (t v) (L.state v) (L.offer v).1).val) p ∧
      Peak U y u (fun v => G.lo + (L.offer v).2.val) e) ↔
    ∀ w ∈ bs.map word, attains (source t) w p ∧ attains target w e := by
  have data := (onPath L y).2.2
  have first := fun B mem => maxima h marks B mem
    (fun v => (G.source (t v) (L.state v) (L.offer v).1).val) (source t) p
    (fun z hz => by unfold source; rw [(data z hz).1,(data z hz).2])
  have second := fun B mem => maxima h marks B mem
    (fun v => G.lo + (L.offer v).2.val) target e
    (fun z hz => by unfold target; rw [(data z hz).2])
  constructor
  · intro test w hw
    obtain ⟨B,mem,rfl⟩ := List.mem_map.mp hw
    obtain ⟨_,src,tgt⟩ := test _ ((marks _).mpr (List.mem_map.mpr ⟨B,mem,rfl⟩))
    exact ⟨(first B mem).mp src,(second B mem).mp tgt⟩
  · intro test u hu
    obtain ⟨B,mem,rfl⟩ := List.mem_map.mp ((marks _).mp hu)
    obtain ⟨src,tgt⟩ := test _ (List.mem_map.mpr ⟨B,mem,rfl⟩)
    exact ⟨(interval h marks B mem).1,(first B mem).mpr src,(second B mem).mpr tgt⟩

theorem pack (ws : List (History G)) (ne : ∀ w ∈ ws, w ≠ []) :
    ∃ bs : List (Block G), ws = bs.map word := by
  induction ws with
  | nil => exact ⟨[],rfl⟩
  | cons w ws ih =>
    obtain ⟨bs,eq⟩ := ih (fun v hv => ne v (List.mem_cons_of_mem _ hv))
    cases w with
    | nil => exact False.elim (ne [] List.mem_cons_self rfl)
    | cons z zs => exact ⟨(z,zs)::bs,congrArg (List.cons _) eq⟩

end Segments

open Segments in
/-- The same cap works for all finite histories and for all sets of factor starts. -/
theorem safe_iff {G : Index.Factor.Game} (t : Tree G) (L : Labeling G) (b : Nat) :
    (∀ y, Safe t b (L.past y)) ↔
    ∀ U, Bad U (fun u => (G.source (t u) (L.state u) (L.offer u).1).val)
      (fun u => G.lo + (L.offer u).2.val) → AtMost (fun u => U u = true) b := by
  constructor
  · rintro safe U ⟨y,p,e,odd,even,_,peaks⟩
    obtain ⟨l,bs,h,part⟩ := partition U (L.past y)
    have marks (u) : U u = true ↔ u ∈ bs.map start := by
      rw [part]
      exact ⟨fun hu => ⟨hu,((onPath L y).2.1 u).mp (peaks u hu).1⟩,And.left⟩
    have le := safe y p e l [] (bs.map word) odd even
      (by rw [List.append_nil]; exact h) ((check t h marks p e).mp peaks)
    exact ⟨bs.map start,by simpa using le,fun u => (marks u).mp⟩
  · intro test y p e l r ws odd even eq good
    have ne (w) (hw : w ∈ ws) : w ≠ [] := by
      obtain ⟨z,hz,_⟩ := (good w hw).1.1
      intro empty
      simp [empty] at hz
    obtain ⟨bs,rfl⟩ := pack ws ne
    obtain ⟨x,h⟩ := endpoint eq
    let U := fun u => decide (u ∈ bs.map start)
    have marks (u) : U u = true ↔ u ∈ bs.map start := by simp [U]
    by_cases empty : bs = []
    · simp [empty]
    have nonempty : ∃ u, U u = true := by
      cases bs with
      | nil => exact False.elim (empty rfl)
      | cons B bs => exact ⟨_,(marks _).mpr (List.mem_map.mpr ⟨B,List.mem_cons_self,rfl⟩)⟩
    obtain ⟨xs,le,sub⟩ := test U ⟨x,p,e,odd,even,nonempty,(check t h marks p e).mpr good⟩
    have nd : ((L.past x).map atNode).Nodup := by
      apply List.pairwise_map.mpr
      apply (onPath L x).1.imp
      intro a c lt eq
      have len := lt.2
      change atNode a = atNode c at eq
      rw [eq] at len
      exact Nat.lt_irrefl _ len
    rw [h,List.map_append] at nd
    have unique := nd.sublist ((starts bs).trans (List.sublist_append_right ..))
    simpa using Nat.le_trans (unique.length_le_of_subset (l₂ := xs)
      (fun u hu => sub u ((marks u).mpr hu))) le

end Cost.Sep
