import Cost.DomainDirect

/-! The two concrete hierarchy languages used in the larger intervals
paragraph. For [0,w] the input must have odd recurrent maximum on
each branch. For [1,w+1] it must have even recurrent maximum. -/
namespace Index.Domain.Challenge
open Factor
open Factor.Odd (pref pref_succ)
open Cost.Prefix (maxEven_succ)

theorem tail_pref (δ : Word.Ray) (i) :
    pref δ (i+1) = δ 0 :: pref (fun j => δ (j+1)) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pref_succ,ih,pref_succ]; rfl

theorem steady {f : Nat → Nat} {e n} (par : e % 2 = 0)
    (tail : ∀ i ≥ n, f i = e) : MaxEven f :=
  ⟨e,par,fun k => ⟨n+k,by omega,tail _ (by omega)⟩,n,fun i hi => Nat.le_of_eq (tail i hi)⟩

theorem stack_lower (lo w m : Nat) (u) (h : Stack.paint lo w m u ≠ 0) :
    lo < Stack.paint lo w m u := by
  open Stack in
    have push_all {s : List Nat} (ok : ∀ k ∈ s, lo < k) (c) :
        ∀ k ∈ push lo m c s, lo < k := by
      intro k inS
      unfold push at inS
      split at inS
      next high =>
        split at inS
        · rcases List.mem_cons.mp inS with rfl|b
          · exact high
          · exact ok _ b
        · rcases List.mem_append.mp inS with b|b
          · exact (List.mem_replicate.mp b).2 ▸ high
          · exact ok _ b
      exact ok _ inS
    have inv (v) : ∀ k ∈ stack lo w m v, lo < k := by
      induction v using Labeling.snocInd with
      | nil => exact push_all (by simp) _
      | snoc v d ih =>
        rw [child]
        generalize e : stack lo w m v = s at ih ⊢
        have tail {k s} (ok : ∀ j ∈ k::s, lo < j) : ∀ j ∈ s, lo < j :=
          fun j hj => ok j (List.mem_cons_of_mem _ hj)
        match s,d with
        | [],_ | 0::_,_ => simp [step]
        | (k+1)::s,false =>
          rw [step]; apply push_all; split; exact ih; exact tail ih
        | (k+1)::s,true =>
          rw [step]; split; exact tail ih; simp
    have atU := inv u
    unfold paint at h ⊢
    cases e : stack lo w m u with
    | nil => rw [e] at h; exact (h rfl).elim
    | cons k s => rw [e] at atU; exact atU k List.mem_cons_self

def hierarchy (lo w : Nat) : Aut (w+1) where
  states := w+1
  initial _ := true
  priority q := q.val + (1-lo)
  delta a q _ _ := decide (q = a)

theorem hierarchy_iff (lo w) (t : InputTree (w+1)) :
    (hierarchy lo w).accepts t ↔
    ∀ δ : Word.Ray, MaxEven (fun i => (t (pref δ i)).val + (1-lo)) := by
  constructor
  · rintro ⟨r,h,a⟩
    have eq : r = t := funext fun u => by simpa [hierarchy] using h.2 u
    exact eq ▸ a
  · exact fun h => ⟨t,⟨rfl,fun _ => by simp [hierarchy]⟩,h⟩

theorem hierarchy_strict (lo w) (small : lo ≤ 1) (pos : 1 ≤ lo+w) :
    ¬ HasIndex (hierarchy lo w) lo w := by
  apply direct _ lo w (2*lo) (by omega)
  · intro m
    let p := Stack.paint lo w m
    have G : Good (lo+w+1) false p := Stack.good _ _ _ _ (by simp)
    let stop : Fin (w+1) := ⟨1-lo,by omega⟩
    let bit (u : Addr) : Fin (w+1) :=
      if p u = 0 then stop else ⟨p u - (lo+1),by have := G.1 u; omega⟩
    have code (u) (h : p u ≠ 0) : (bit u).val + (1-lo) + 2*lo = p u := by
      have : lo < p u := stack_lower _ _ _ _ h
      simp only [bit,ite_eq_right h]
      omega
    let t : InputTree (w+1) := fun a => match a with
      | true::u => bit u
      | _ => stop
    refine ⟨t,t,⟨⟨rfl,fun _ => by simp [hierarchy]⟩,fun δ => ?_⟩,code⟩
    apply maxEven_succ.mp
    simp only [tail_pref]
    have par : (stop.val + (1-lo)) % 2 = 0 := by unfold stop; dsimp; omega
    cases a : δ 0 with
    | false => exact steady (n := 0) par (fun _ _ => rfl)
    | true =>
      let d : Word.Ray := fun i => δ (i+1)
      change MaxEven (fun i => (bit (pref d i)).val + (1-lo))
      by_cases live : ∀ i, p (pref d i) ≠ 0
      · obtain ⟨c,even,often,N,le⟩ := (G.2.2 d).1
        dsimp only at often le
        obtain ⟨i,_,hi⟩ := often 0
        have := code _ (live i)
        refine ⟨c-2*lo,by omega,fun n => ?_,N,fun j hj => ?_⟩
        · obtain ⟨k,hk,e⟩ := often n
          have := code _ (live k)
          exact ⟨k,hk,by dsimp only; omega⟩
        · have := le _ hj
          have := code _ (live j)
          dsimp only; omega
      · simp only [Classical.not_forall,Classical.not_not,ne_eq] at live
        obtain ⟨n,h⟩ := live
        exact steady (n := n) par (fun i hi => by simp [bit,zeros G d hi h])
  · intro t r s a b u
    have e : r u = t u := by simpa [hierarchy] using a.2 u
    have f : s u = t u := by simpa [hierarchy] using b.2 u
    rw [e,f]

end Index.Domain.Challenge
