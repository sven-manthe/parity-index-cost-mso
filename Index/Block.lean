import Index.Factor
import Index.Raw

/-! Hit blocks and consecutive factors (Lemma `block`). We prove both
inequalities in cap form, for each fixed source priority, then specialize
to the greatest even target and the digit tests of `Index.Round.Safe`. -/
namespace Index.Block

open Factor
variable {α : Type} (src : α → Nat) (hit : α → Bool)

/-- Maximum since the previous hit, initially zero. Reset *after* a hit. -/
def next (s : Nat) (x : α) := if hit x then 0 else max s (src x)

def carry (s : Nat) (w : List α) := w.foldl (next src hit) s

/-- One output per letter, including blanks. No output for a trailing
unfinished block beyond the blanks already written. -/
def emit : Nat → List α → List (Option Nat)
  | _, [] => []
  | s, x :: w =>
    (if hit x then some (max s (src x)) else none) :: emit (next src hit s x) w

def Good (p : Nat) (b : List α) :=
  attains src b p ∧ ∃ x ∈ b, hit x = true

def Factors (p h : Nat) (w : List α) :=
  ∀ l r (bs : List (List α)), w = l ++ bs.flatten ++ r →
    (∀ b ∈ bs, Good src hit p b) → bs.length ≤ h

def Low (p : Nat) (ys : List (Option Nat)) := ∀ n, some n ∈ ys → n ≤ p

def Emissions (p h : Nat) (ys : List (Option Nat)) :=
  ∀ l m r, ys = l ++ m ++ r → Low p m → m.count (some p) ≤ h

variable {src hit} {p h s : Nat} {w u : List α}

theorem emit_append (src : α → Nat) (hit : α → Bool) (s : Nat) (u w : List α) :
    emit src hit s (u ++ w) =
      emit src hit s u ++ emit src hit (carry src hit s u) w := by
  induction u generalizing s with
  | nil => rfl
  | cons x u ih =>
    simp only [List.cons_append,emit,ih,carry,List.foldl_cons]

private theorem split_at {l r : List (Option Nat)}
    (e : emit src hit s w = l ++ r) :
    ∃ a b, w = a ++ b ∧ emit src hit s a = l ∧ emit src hit (carry src hit s a) b = r := by
  induction l generalizing s w with
  | nil => exact ⟨[],w,rfl,rfl,e⟩
  | cons y l ih =>
    cases w with
    | nil => simp [emit] at e
    | cons x w =>
      rw [emit,List.cons_append] at e
      obtain ⟨a,b,eq,left,out⟩ := ih (List.cons.inj e).2
      exact ⟨x :: a,b, by rw [eq,List.cons_append],by rw [emit,left,(List.cons.inj e).1],out⟩

/- N_p ≤ F. At the left endpoint recover an actual unfinished block.
A smaller emission adds its entire block to the next factor's padding. -/

private def Pending (src : α → Nat) (u : List α) (s : Nat) :=
  (∀ x ∈ u, src x ≤ s) ∧ (s = 0 ∨ ∃ x ∈ u, src x = s)

private theorem add_letter {x : α} (hu : Pending src u s) :
    attains src (u ++ [x]) (max s (src x)) := by
  constructor
  · by_cases h : s ≤ src x
    · exact ⟨x, by simp, (Nat.max_eq_right h).symm⟩
    · rcases hu.2 with hz|⟨a,ha,eq⟩
      · omega
      · exact ⟨a,List.mem_append_left _ ha,by omega⟩
  · intro y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact Nat.le_trans (hu.1 y hy) (Nat.le_max_left _ _)
    · rw [List.mem_singleton.mp hy]
      exact Nat.le_max_right _ _

private theorem pending_suffix (hit : α → Bool) (w : List α) (hu : Pending src u s) :
    ∃ l v, u ++ w = l ++ v ∧ Pending src v (carry src hit s w) := by
  induction w generalizing s u with
  | nil => exact ⟨[],u,by simp,hu⟩
  | cons x w ih =>
    change ∃ l v, u ++ x :: w = l ++ v ∧ Pending src v (carry src hit (next src hit s x) w)
    by_cases hx : hit x = true
    · rw [next,ite_eq_left hx]
      obtain ⟨l,v,e,hv⟩ := ih (u := []) (s := 0) (by simp [Pending])
      exact ⟨u ++ x :: l,v,by simpa using congrArg (fun z => u ++ x :: z) e,hv⟩
    · rw [next,ite_eq_right hx]
      have h := add_letter (x := x) hu
      obtain ⟨l,v,e,hv⟩ := ih ⟨h.2,Or.inr h.1⟩
      exact ⟨l,v,by simpa using e,hv⟩

private theorem witness {pad : List α} (hu : Pending src u s)
    (hp : ∀ x ∈ pad, src x ≤ p) (low : Low p (emit src hit s w)) :
    ∃ (bs : List (List α)) (r : List α), pad ++ u ++ w = bs.flatten ++ r ∧
      (∀ b ∈ bs, Good src hit p b) ∧ bs.length = (emit src hit s w).count (some p) := by
  induction w generalizing s u pad with
  | nil => exact ⟨[],pad ++ u,by simp,by simp,by simp [emit]⟩
  | cons x w ih =>
    rw [emit] at low ⊢
    have tail : Low p (emit src hit (next src hit s x) w) :=
      fun n hn => low n (List.mem_cons_of_mem _ hn)
    have h := add_letter (x := x) hu
    by_cases hx : hit x = true
    · rw [next,ite_eq_left hx] at tail
      rw [next,ite_eq_left hx,ite_eq_left hx]
      have le : max s (src x) ≤ p := low _ (by simp [hx])
      have bounded : ∀ y ∈ pad ++ (u ++ [x]), src y ≤ p := by
        intro y hy
        exact (List.mem_append.mp hy).elim (hp y) (fun hy => Nat.le_trans (h.2 y hy) le)
      have empty : Pending src [] 0 := by simp [Pending]
      by_cases eq : max s (src x) = p
      · obtain ⟨bs,r,e,good,len⟩ := ih (pad := []) empty (by simp) tail
        refine ⟨(pad ++ (u ++ [x])) :: bs,r,?_,?_,?_⟩
        · simp at e
          simp [e]
        · intro b hb
          rcases List.mem_cons.mp hb with rfl|hb
          · obtain ⟨y,hy,ey⟩ := h.1
            exact ⟨⟨⟨y,List.mem_append_right _ hy,ey.trans eq⟩,bounded⟩,x,by simp,hx⟩
          · exact good b hb
        · simp [eq,len]
      · obtain ⟨bs,r,e,good,len⟩ := ih empty bounded tail
        exact ⟨bs,r,by simpa using e,good,by simp [eq,len]⟩
    · rw [next,ite_eq_right hx] at tail
      rw [next,ite_eq_right hx,ite_eq_right hx]
      obtain ⟨bs,r,e,good,len⟩ := ih ⟨h.2,Or.inr h.1⟩ hp tail
      exact ⟨bs,r,by simpa using e,good,by simp [len]⟩

theorem Factors.emissions (hf : Factors src hit p h w) :
    Emissions p h (emit src hit 0 w) := by
  intro l m r e low
  rw [List.append_assoc] at e
  obtain ⟨a,b,rfl,_,tail⟩ := split_at e
  obtain ⟨c,d,rfl,rfl,_⟩ := split_at tail
  obtain ⟨l',u,ea,hu⟩ := pending_suffix hit a (src := src) (u := []) (s := 0)
    (by simp [Pending])
  simp only [List.nil_append] at ea
  obtain ⟨bs,r',ec,good,len⟩ := witness (pad := []) hu (by simp) low
  simp only [List.nil_append] at ec
  rw [← len]
  apply hf l' (r' ++ d) bs _ good
  rw [ea,List.append_assoc,← List.append_assoc u,ec]
  simp

/- F ≤ 2 N_p + 2. A factor without a p-emission leaves p pending
and cannot have started with p pending. We can charge one such factor
to the next emitting factor, or to the unfinished end of the chain. -/

private theorem bounded (hit : α → Bool) (hs : s ≤ p) (hw : ∀ x ∈ w, src x ≤ p) :
    Low p (emit src hit s w) ∧ carry src hit s w ≤ p := by
  induction w generalizing s with
  | nil => exact ⟨by simp [Low,emit],hs⟩
  | cons x w ih =>
    have h : max s (src x) ≤ p := Nat.max_le.mpr ⟨hs,hw _ (by simp)⟩
    have hn : next src hit s x ≤ p := by unfold next; split <;> omega
    obtain ⟨low,le⟩ := ih hn (fun y hy => hw _ (by simp [hy]))
    refine ⟨?_,le⟩
    intro n mem
    rw [emit] at mem
    rcases List.mem_cons.mp mem with eq|mem
    · split at eq <;> simp_all only [Option.some.injEq,reduceCtorEq]
    · exact low n mem

private theorem after_hit (s : Nat) (hw : ∀ x ∈ w, src x ≤ p)
    (hh : ∃ x ∈ w, hit x = true) : carry src hit s w ≤ p := by
  induction w generalizing s with
  | nil => simp at hh
  | cons x w ih =>
    have ht : ∀ y ∈ w, src y ≤ p := fun y hy => hw _ (by simp [hy])
    change carry src hit (next src hit s x) w ≤ p
    by_cases h : hit x = true
    · rw [next,ite_eq_left h]
      exact (bounded hit (Nat.zero_le p) ht).2
    · obtain ⟨y,hy,eq⟩ := hh
      rcases List.mem_cons.mp hy with rfl|hy
      · contradiction
      · exact ih _ ht ⟨y,hy,eq⟩

private theorem silent (hs : s ≤ p) (hw : ∀ x ∈ w, src x ≤ p)
    (no : some p ∉ emit src hit s w) :
    (s = p → ∀ x ∈ w, hit x ≠ true) ∧
    (s = p ∨ (∃ x ∈ w, src x = p) → carry src hit s w = p) := by
  induction w generalizing s with
  | nil => simp [carry]
  | cons x w ih =>
    rw [emit] at no
    have h : max s (src x) ≤ p := Nat.max_le.mpr ⟨hs,hw _ (by simp)⟩
    have ht : ∀ y ∈ w, src y ≤ p := fun y hy => hw _ (by simp [hy])
    have hn : next src hit s x ≤ p := by unfold next; split <;> omega
    obtain ⟨nohit,last⟩ := ih hn ht (fun m => no (List.mem_cons_of_mem _ m))
    have step (e : max s (src x) = p) : hit x ≠ true ∧ next src hit s x = p := by
      have hh : hit x ≠ true := fun hh => no (by simp [hh,e])
      exact ⟨hh,by rw [next,ite_eq_right hh,e]⟩
    constructor
    · intro eq y hy
      obtain ⟨hh,en⟩ := step (by omega)
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hh
      · exact nohit en _ hy
    · intro cond
      apply last
      rcases cond with eq|⟨y,hy,eq⟩
      · exact Or.inl (step (by omega)).2
      rcases List.mem_cons.mp hy with rfl|hy
      · exact Or.inl (step (by omega)).2
      · exact Or.inr ⟨y,hy,eq⟩

private theorem chain {bs : List (List α)} (hs : s ≤ p)
    (good : ∀ b ∈ bs, Good src hit p b) :
    Low p (emit src hit s bs.flatten) ∧
    bs.length + (if s = p then 1 else 0) ≤
      2 * (emit src hit s bs.flatten).count (some p) + 1 := by
  induction bs generalizing s with
  | nil => simp [Low,emit]; split <;> omega
  | cons b bs ih =>
    obtain ⟨⟨atp,hw⟩,hh⟩ := good b (by simp)
    obtain ⟨low,le⟩ := bounded hit hs hw
    obtain ⟨low',length⟩ := ih le (fun c hc => good _ (by simp [hc]))
    rw [List.flatten_cons,emit_append,List.count_append,List.length_cons]
    refine ⟨fun n hn => (List.mem_append.mp hn).elim (low n) (low' n),?_⟩
    by_cases h : some p ∈ emit src hit s b
    · have := List.count_pos_iff.mpr h
      split <;> omega
    · obtain ⟨nohit,last⟩ := silent hs hw h
      obtain ⟨x,hx,hx'⟩ := hh
      have ne : s ≠ p := fun e => nohit e x hx hx'
      rw [ite_eq_right ne]
      rw [ite_eq_left (last (Or.inr atp))] at length
      omega

theorem Emissions.factors (he : Emissions p h (emit src hit 0 w)) :
    Factors src hit p (2*h+2) w := by
  intro l r bs e good
  cases bs with
  | nil => simp
  | cons b bs =>
    obtain ⟨⟨_,hw⟩,hh⟩ := good b (by simp)
    obtain ⟨low,len⟩ := chain (bs := bs) (after_hit (carry src hit 0 l) hw hh)
      (fun c hc => good _ (by simp [hc]))
    let s := carry src hit 0 l
    have count := he (emit src hit 0 l ++ emit src hit s b) _
      (emit src hit (carry src hit (carry src hit s b) bs.flatten) r)
      (by simp only [s,e,List.flatten_cons,List.append_assoc,emit_append]) low
    rw [List.length_cons]
    omega

/- The emission tests agree exactly with those on the digit actions. -/

/-- Number of lower odd priorities, followed by the increment bit. -/
def action : Option Nat → Round.Action
  | none => ⟨0,0,by decide⟩
  | some n => ⟨n / 2,n % 2,by omega⟩

private theorem low_iff {ys : List (Option Nat)} {i : Nat} :
    Low (2*i+1) ys ↔ ∀ a ∈ ys.map action, a.n ≤ i := by
  constructor
  · intro low a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    cases y with
    | none => exact Nat.zero_le _
    | some n =>
      have := low n hy
      change n / 2 ≤ i
      omega
  · intro le n hn
    have := le _ (List.mem_map.mpr ⟨some n,hn,rfl⟩)
    change n / 2 ≤ i at this
    omega

private theorem sum_occ (ys : List (Option Nat)) (i : Nat) :
    ((ys.map action).map (Round.occ i)).sum = ys.count (some (2*i+1)) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.count_cons,Nat.add_comm]
    congr 1
    cases y with
    | none => simp [action,Round.occ]; exact ite_self _
    | some n =>
      simp only [action,Round.occ,beq_iff_eq,Option.some.injEq]
      change (if n / 2 = i then n % 2 else 0) = if n = 2*i+1 then 1 else 0
      split <;> split <;> omega

theorem round_safe_iff {ys : List (Option Nat)} {d : Nat} :
    Round.Safe d h (ys.map action) ↔ ∀ i, i < d → Emissions (2*i+1) h ys := by
  constructor
  · intro hs i hi l m r eq low
    rw [← sum_occ]
    exact hs i hi (l.map action) _ (r.map action) (by simp [eq]) (low_iff.mp low)
  · intro he i hi l m r eq low
    obtain ⟨u,v,rfl,eu,rfl⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨a,b,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp eu
    rw [sum_occ]
    exact he i hi a b v rfl (low_iff.mpr low)

variable {G : Game} {t : Tree G} {v : History G} {d k : Nat}

def topHit (z : Step G) := decide (target z = G.lo + G.width)

def actions (t : Tree G) (v : History G) :=
  (emit (source t) topHit 0 v).map action

private theorem target_le (z : Step G) : target z ≤ G.lo + G.width :=
  Nat.add_le_add_left (Nat.le_of_lt_succ z.2.1.2.isLt) _

/-- At greatest even target, factor safety gives all digit tests, including
any extra digits for priorities above the source palette. -/
theorem actions_safe (even : (G.lo + G.width) % 2 = 0)
    (hs : Factor.Safe t h v) (d : Nat) : Round.Safe d h (actions t v) := by
  apply round_safe_iff.mpr
  intro i _
  apply Factors.emissions
  intro l r bs eq good
  apply hs _ _ l r bs (show (2*i+1) % 2 = 1 by omega) even eq
  intro b hb
  obtain ⟨att,x,hx,hit⟩ := good b hb
  exact ⟨att,⟨x,hx,of_decide_eq_true hit⟩,fun y _ => target_le y⟩

/-- Remaining tests at strictly lower targets, after the top is handled
by the digit actions. -/
def BelowTop (t : Tree G) (k : Nat) (v : History G) :=
  ∀ (p e : Nat) (l r : History G) (bs : List (History G)),
    p % 2 = 1 → e % 2 = 0 → e < G.lo + G.width → v = l ++ bs.flatten ++ r →
    (∀ b ∈ bs, attains (source t) b p ∧ attains target b e) →
    bs.length ≤ k

/-- Combining the lower tests with digit safety. There must be a digit
for each odd source color, i.e. at least ⌊colors/2⌋ digits. -/
theorem factor_safe (digits : G.colors / 2 ≤ d) (lower : BelowTop t k v)
    (hs : Round.Safe d h (actions t v)) : Factor.Safe t (max k (2*h+2)) v := by
  intro p e l r bs hp he eq good
  by_cases lt : e < G.lo + G.width
  · exact Nat.le_trans (lower p e l r bs hp he lt eq good) (Nat.le_max_left _ _)
  by_cases empty : bs = []
  · simp [empty]
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil bs empty
  obtain ⟨⟨⟨x,_,ex⟩,_⟩,⟨y,_,ey⟩,_⟩ := good b hb
  have hx : source t x < G.colors := (G.source _ _ _).isLt
  have hy := target_le y
  have top : e = G.lo + G.width := by omega
  have cap := round_safe_iff.mp hs (p/2) (by omega)
  rw [show 2*(p/2)+1 = p by omega] at cap
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  apply cap.factors l r bs eq
  intro b' hb'
  obtain ⟨att,⟨z,hz,ez⟩,_⟩ := good b' hb'
  exact ⟨att,z,hz,decide_eq_true (ez.trans top)⟩


/-- The lower tests are local to hit-free intervals. This includes the
initial and trailing intervals and the case where there is no hit. -/
theorem belowTop_iff :
    BelowTop t k v ↔ ∀ l m r, v = l ++ m ++ r →
      (∀ z ∈ m, topHit z ≠ true) → Factor.Safe t k m := by
  constructor
  · intro lower l m r eq free p e a b bs hp he em good
    by_cases empty : bs = []
    · simp [empty]
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil bs empty
    obtain ⟨⟨z,hz,ez⟩,_⟩ := (good c hc).2
    have mem : z ∈ bs.flatten := List.mem_flatten.mpr ⟨c,hc,hz⟩
    have ne : target z ≠ G.lo + G.width :=
      fun h => free z (by simp [em,mem]) (decide_eq_true h)
    have le := target_le z
    exact lower p e (l ++ a) (b ++ r) bs hp he (by omega) (by simp [eq,em]) good
  · intro localSafe p e l r bs hp he lt eq good
    have free : ∀ z ∈ bs.flatten, topHit z ≠ true := by
      intro z hz hit
      obtain ⟨b,hb,hz⟩ := List.mem_flatten.mp hz
      have le := (good b hb).2.2 z hz
      have et : target z = G.lo + G.width := of_decide_eq_true hit
      omega
    exact localSafe l _ r eq free p e [] [] bs hp he (by simp) good

/-- On genuine updates, avoiding overflow at all prefixes discharges
the top test. No hypothesis on routing applies here. -/
theorem factor_safe_of_no_overflow {K x : Nat} (digits : G.colors / 2 ≤ d)
    (lower : BelowTop t k v) (base : 0 < K)
    (avoid : ∀ a b, v = a ++ b → Round.run K x (actions t a) < K^d) :
    Factor.Safe t (max k (2 * (K^d - 1) + 2)) v := by
  apply factor_safe digits lower
  apply Round.raw_safe (x := x) base
  intro l r e
  obtain ⟨a,b,eq,rfl,_⟩ := List.map_eq_append_iff.mp e
  obtain ⟨u,w,ev,rfl,_⟩ := split_at eq
  exact avoid _ _ ev
end Index.Block
