import Cost.DomainChallenge

/-! A finite-depth stack of calls. An even level can repeat forever by
the left edge and exits to its continuation by the right edge. An odd
level has m+1 copies, each consumed by the left edge, and aborts to
padding on the right. Every left edge calls the next lower level before
resuming the continuation. Level lo is the empty call. -/
namespace Index.Domain.Challenge.Stack
open Factor Round
open Factor.Odd (pref pref_succ)

variable (lo w m : Nat)

def push (c : Nat) (s : List Nat) : List Nat :=
  if lo < c then
    if c % 2 = 0 then c :: s else List.replicate (m+1) c ++ s
  else s

def step : List Nat → Bool → List Nat
  | [],_ | 0::_,_ => []
  | (c+1)::s,false => push lo m c (if (c+1) % 2 = 0 then (c+1)::s else s)
  | (c+1)::s,true => if (c+1) % 2 = 0 then s else []

def stack (u : Addr) := u.foldl (step lo m) (push lo m (lo+w+1) [])
def paint (u : Addr) := (stack lo w m u).headD 0

theorem child (u : Addr) (d : Bool) :
    stack lo w m (u++[d]) = step lo m (stack lo w m u) d := by
  simp [stack,List.foldl_append]

private theorem push_bound {c top : Nat} {s : List Nat}
    (h : c ≤ top) (hs : ∀ x ∈ s, x ≤ top) :
    ∀ x ∈ push lo m c s, x ≤ top := by
  intro x hx
  unfold push at hx
  split at hx
  · split at hx
    · rcases List.mem_cons.mp hx with rfl|mem
      · exact h
      · exact hs _ mem
    · rcases List.mem_append.mp hx with mem|mem
      · exact (List.mem_replicate.mp mem).2 ▸ h
      · exact hs _ mem
  exact hs _ hx

private theorem bounded (u : Addr) : paint lo w m u ≤ lo+w+1 := by
  have inv (v : Addr) : ∀ x ∈ stack lo w m v, x ≤ lo+w+1 := by
    induction v using Labeling.snocInd with
    | nil => exact push_bound lo m (Nat.le_refl _) (by simp)
    | snoc v d ih =>
      rw [child]
      generalize h : stack lo w m v = s at ih ⊢
      match s,d with
      | [],_ | 0::_,_ => simp [step]
      | (c+1)::s,false =>
        have hc := ih _ List.mem_cons_self
        rw [step]
        apply push_bound lo m (by omega)
        split
        · exact ih
        · exact fun _ hx => ih _ (List.mem_cons_of_mem _ hx)
      | (c+1)::s,true =>
        rw [step]
        split
        · exact fun _ hx => ih _ (List.mem_cons_of_mem _ hx)
        · simp
  have all := inv u
  unfold paint
  cases h : stack lo w m u with
  | nil => simp
  | cons c s => rw [h] at all; exact all _ List.mem_cons_self

private theorem recurrent (f : Nat → Nat) (b : Nat) (bound : ∀ i, f i ≤ b) :
    ∃ c, Often (fun i => f i = c) ∧ Eventually (fun i => f i ≤ c) := by
  obtain ⟨c,tail,least⟩ := least_nat (p := fun c => Eventually (fun i => f i ≤ c))
    ⟨b,0,fun _ _ => bound _⟩
  refine ⟨c,?_,tail⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨n,skip⟩ := not_often no
  obtain ⟨k,le⟩ := tail
  have lt (i) (hi : max n k ≤ i) : f i < c :=
    Nat.lt_of_le_of_ne (le _ (by omega)) (skip _ (by omega))
  have pos := lt _ (Nat.le_refl _)
  have := least (c-1) ⟨max n k,fun i hi => by have := lt i hi; omega⟩
  omega

/-- After the last occurrence of a larger level, the number of copies
of c on the stack can never grow. A visit to c can preserve the count
only on the left edge of an even level. -/
private theorem count_step (c : Nat) (pos : 0 < c) (s : List Nat) (d : Bool)
    (bound : s.headD 0 ≤ c) :
    (step lo m s d).count c ≤ s.count c ∧
    (s.headD 0 = c → (step lo m s d).count c = s.count c → c % 2 = 0 ∧ d = false) := by
  match s with
  | [] | 0::_ => simp [step,Nat.ne_of_lt pos]
  | (k+1)::s =>
    change k+1 ≤ c at bound
    have ne : k ≠ c := by omega
    have no_new (v : List Nat) : (push lo m k v).count c = v.count c := by
      unfold push
      split
      · split
        · exact List.count_cons_of_ne ne
        · simp [List.count_replicate,ne]
      · rfl
    cases d <;> rw [step] <;> try rw [no_new]
    all_goals
      split <;> by_cases e : k+1 = c <;> simp [e] <;> omega

theorem good (mixed : Bool) (bound : mixed = true → lo = 0 ∧ w = 2) :
    Good (lo+w+1) mixed (paint lo w m) := by
  refine ⟨bounded lo w m,?_,?_⟩
  · intro u d z
    unfold paint at *
    rw [child]
    generalize h : stack lo w m u = s at z ⊢
    match s with
    | [] | 0::_ => rfl
    | (_+1)::_ => simp at z
  intro δ
  let f (i : Nat) := paint lo w m (pref δ i)
  obtain ⟨c,often,N,le⟩ := recurrent f (lo+w+1) (fun _ => bounded lo w m _)
  by_cases z : c = 0
  · subst c
    exact ⟨⟨0,rfl,often,N,le⟩,fun _ live => by
      obtain ⟨i,_,e⟩ := often 0
      exact (live i e).elim⟩
  let count (i : Nat) := (stack lo w m (pref δ i)).count c
  have dec (i) (hi : N ≤ i) : count (i+1) ≤ count i ∧
      (f i = c → count (i+1) = count i → c % 2 = 0 ∧ δ i = false) := by
    unfold count
    rw [pref_succ,child]
    exact count_step lo m c (by omega) _ _ (le i hi)
  obtain ⟨M,hm,stable⟩ := Selection.rank_tail (lt := (· < ·)) Nat.lt_wfRel.wf count N
    (fun i hi => Nat.eq_or_lt_of_le (dec i hi).1)
  have at_c (i) (hi : M ≤ i) (e : f i = c) : c % 2 = 0 ∧ δ i = false :=
    (dec i (by omega)).2 e (((stable (i+1) (by omega)).1).trans (stable i hi).1.symm)
  obtain ⟨j,hj,ej⟩ := often M
  have even := (at_c j hj ej).1
  refine ⟨⟨c,even,often,N,le⟩,?_⟩
  intro mixed' live
  obtain ⟨rfl,rfl⟩ := bound mixed'
  have top : c ≤ 0+2+1 := ej ▸ bounded 0 2 m (pref δ j)
  refine ⟨M,fun i hi => ?_⟩
  by_cases eq : f i = c
  · exact (at_c i hi eq).2
  have nz : f i ≠ 0 := live i
  have one : f i = 1 := by have := le i (by omega); omega
  cases h : δ i with
  | false => rfl
  | true =>
    apply False.elim
    apply live (i+1)
    change (stack _ _ _ (pref δ i)).headD 0 = 1 at one
    rw [paint,pref_succ,h,child]
    generalize e : stack 0 2 m (pref δ i) = s at one ⊢
    cases s with
    | nil => simp at one
    | cons k s =>
      change k = 1 at one
      subst k
      rfl

end Index.Domain.Challenge.Stack
