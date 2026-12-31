import Index.Sharp.Uniform
import Index.Sharp.USignal
import Index.Sharp.Extend

/-! A layer which keeps receiving tokens and no longer emits. Its
pending block may already be nonempty when this suffix starts.
The growing blocks induce unambiguous cuts and interval products. -/
namespace Index.Sharp.Block

variable {X : Type} {A : Alg X} {r : Nat}

private structure Growth (A : Alg X) (r : Nat) where
  B : Nat → Block A r
  grow : ∀ i, (B i).Prefix (B (i+1))
  inc : ∀ i, (B (i+1)).n = (B i).n + 1

namespace Growth
variable (G : Growth A r) {i j l m : Nat}

private theorem length (i : Nat) : (G.B i).n = (G.B 0).n + i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [G.inc,ih,Nat.add_assoc]

private theorem reaches (i : Nat) : i ≤ (G.B i).n := by rw [G.length]; omega

private theorem past (ij : i ≤ j) : (G.B i).Prefix (G.B j) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Prefix.refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le ij with rfl|lt
    · exact Prefix.refl _
    exact (ih (by omega)).trans (G.grow j)

private def point (i : Nat) := (G.B i).cut i
private def segment (i j : Nat) := (G.B j).prod i j

private theorem cut (hi : i ≤ (G.B m).n) : (G.B m).cut i = G.point i := by
  rcases Nat.le_total m i with h|h
  · exact (G.past h).cut hi
  · exact ((G.past h).cut (G.reaches i)).symm

private theorem prod (ij : i ≤ j) (hj : j ≤ (G.B m).n) :
    (G.B m).prod i j = G.segment i j := by
  rcases Nat.le_total m j with h|h
  · exact (G.past h).prod ij hj
  · exact ((G.past h).prod ij (G.reaches j)).symm

private theorem lt (ij : i < j) : G.point i < G.point j := by
  have h := (G.B j).lt ij (G.reaches j)
  rwa [G.cut (Nat.le_trans (Nat.le_of_lt ij) (G.reaches j)),G.cut (G.reaches j)] at h

private theorem grows (i : Nat) : i ≤ G.point i := by
  induction i with
  | zero => omega
  | succ i ih =>
    exact Nat.lt_of_le_of_lt ih (G.lt (Nat.lt_succ_self i))

private theorem extend {p : A.M} (hi : 0 < i) (ij : i < j) (jl : j ≤ l)
    (pi : G.segment 0 i = p) (pj : G.segment 0 j = p) (pl : G.segment 0 l = p) :
    G.segment i l = G.segment i j := by
  have ln := G.reaches l
  have jn := Nat.le_trans jl ln
  have hh (u : Nat) (un : u ≤ (G.B l).n) := G.prod (Nat.zero_le u) un
  rw [← G.prod (Nat.le_trans (Nat.le_of_lt ij) jl) ln,
      ← G.prod (Nat.le_of_lt ij) jn]
  exact (G.B l).extend hi ij jl ln
    ((hh i (by omega)).trans pi) ((hh j jn).trans pj) ((hh l ln).trans pl)

private theorem to_return {p : A.M} (hi : 0 < i) (ij : i < j)
    (pi : G.segment 0 i = p) (pj : G.segment 0 j = p)
    (none : ∀ l, i < l → l < j → G.segment 0 l ≠ p)
    (endAt : (G.B m).n = j) :
    Returns (A := A) (G.B m).prod (G.B m).n p (G.segment i j) := by
  rw [endAt]
  refine ⟨i,hi,ij,(G.prod (Nat.zero_le _) (by omega)).trans pi,
    (G.prod (Nat.zero_le _) (by omega)).trans pj,G.prod (by omega) (by omega),?_⟩
  intro l il lj
  rw [G.prod (Nat.zero_le l) (by omega)]
  exact none l il lj

/-- A start with product x to its next return has product x all
the way to every later occurrence of this prefix product. -/
private def marked (p x : A.M) (i : Nat) : Prop :=
  G.segment 0 i = p ∧ ∀ j, i < j → G.segment 0 j = p → G.segment i j = x

private theorem mark_of_return {p x : A.M}
    (ret : Returns (A := A) (G.B m).prod (G.B m).n p x) :
    G.segment 0 (G.B m).n = p ∧
    ∃ i, G.marked p x i ∧ ∀ l, G.segment 0 l = p → l < (G.B m).n → l ≤ i := by
  obtain ⟨i,hi,im,pi,pm,xx,none⟩ := ret
  have ini := (G.prod (Nat.zero_le i) (Nat.le_of_lt im)).symm.trans pi
  have fin := (G.prod (Nat.zero_le _) (Nat.le_refl (G.B m).n)).symm.trans pm
  have eq := (G.prod (Nat.le_of_lt im) (Nat.le_refl (G.B m).n)).symm.trans xx
  have last : ∀ l, G.segment 0 l = p → l < (G.B m).n → l ≤ i := by
    intro l pl lm
    exact Nat.le_of_not_gt fun il =>
      none l il lm ((G.prod (Nat.zero_le _) (Nat.le_of_lt lm)).trans pl)
  refine ⟨fin,i,⟨ini,?_⟩,last⟩
  intro j ij pj
  have mj : (G.B m).n ≤ j := Nat.le_of_not_gt (fun jm =>
    Nat.not_le_of_lt ij (last j pj jm))
  exact (G.extend hi im mj ini fin pj).trans eq

end Growth

/-- Along a cheap run, a prefix product and a complete configuration
recur simultaneously. Any long enough pair gives a signal already at
the very next return of that prefix. -/
theorem signals {s : Nat → X} {K : Nat} {C : Cheap A s K}
    (B : Nat → Block A r) (P : A.M)
    (grow : ∀ i, (B i).Prefix (B (i+1)))
    (inc : ∀ i, (B (i+1)).n = (B i).n + 1)
    (init : C.has 0 ((B 0).cut 0) P)
    (good : ∀ i, (B i).Covered C) :
    Round.Often (fun i => (B (i+1)).Signal P) := by
  let G : Growth A r := ⟨B,grow,inc⟩
  have cov {i j : Nat} (ij : i ≤ j) :
      C.has (G.point i) (G.point j) (G.segment i j) := by
    have H := (G.B j).cover (good j) ij (G.reaches j)
    rwa [G.cut (Nat.le_trans ij (G.reaches j)),G.cut (G.reaches j),G.prod ij (G.reaches j)] at H
  let colors := A.elts.prod (Listing.fin K)
  obtain ⟨⟨p,c⟩,_,freq⟩ := Selection.often_finite
    (xs := colors.elems)
    (p := fun z i => G.segment 0 i = z.1 ∧ C.color (G.point i) = z.2)
    (fun n => ⟨n,Nat.le_refl _,(_, _),colors.covers _,rfl,rfl⟩)
  intro n
  obtain ⟨i,hi,pi,ci⟩ := freq ((G.B 0).n + n + 1)
  obtain ⟨t,it,hit⟩ := C.often (G.point i)
  obtain ⟨j,hj,pj,cj⟩ := freq (t+1)
  have ij : i < j := by have := G.grows i; omega
  have tj : t < G.point j := Nat.lt_of_lt_of_le hj (G.grows j)
  have pre := cov (Nat.zero_le i)
  change C.has 0 (G.point 0) P at init
  rw [pi] at pre
  have start := C.join (Nat.zero_le _) (Nat.le_of_lt (G.lt (show 0 < i by omega))) init pre
  have sig := C.accept (G.lt ij) start (cov (Nat.le_of_lt ij)) (ci.trans cj.symm) ⟨t,it,tj,hit⟩
  obtain ⟨l,⟨il,lj,pl⟩,first⟩ := Round.least_nat
    (p := fun l => i < l ∧ l ≤ j ∧ G.segment 0 l = p) ⟨j,ij,Nat.le_refl _,pj⟩
  have pos : 0 < i := by omega
  rw [G.extend pos il lj pi pl pj] at sig
  let m := l - (G.B 0).n - 1
  have endAt : (G.B (m+1)).n = l := by
    rw [G.length]
    unfold m
    omega
  have ret := G.to_return pos il pi pl (fun a ia al pa =>
    Nat.not_le_of_lt al (first a ⟨ia,by omega,pa⟩)) endAt
  exact ⟨m,by unfold m; omega,p,_,ret,sig⟩

private theorem recurring_cuts {p : Nat → Prop} (often : Round.Often p) :
    ∃ t : Nat → Nat, (∀ n, t n < t (n+1)) ∧ ∀ n, p (t n) := by
  obtain ⟨pick,ok⟩ := Classical.axiomOfChoice often
  let t (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) (pick 0) (fun _ i => pick (i+1)) n
  refine ⟨t, fun n => (ok (t n+1)).1, ?_⟩
  intro n
  cases n with
  | zero => exact (ok 0).2
  | succ n => exact (ok (t n+1)).2

/-- Under the greedy cap, recurrent signals yield one uniformly cheap
accepting path. The proof concatenates at the starts of the returns.
The interval bound applies to each entire gap between selected starts. -/
theorem low_of_signals {s : Nat → X} {low : Nat → Prop} {k h b : Nat}
    {R : Real A s low} (B : Nat → Block A r) (P : A.M)
    (grow : ∀ i, (B i).Prefix (B (i+1)))
    (inc : ∀ i, (B (i+1)).n = (B i).n + 1)
    (init : R.ok 0 ((B 0).cut 0) P b)
    (good : ∀ i, (B i).Bounded R h ∧ (B i).Capped k)
    (often : Round.Often (fun i => (B (i+1)).Signal P)) :
    low ((b + uniformBound A k h) + 2 * uniformBound A k h) := by
  let G : Growth A r := ⟨B,grow,inc⟩
  have cov {i j : Nat} (ij : i ≤ j) :
      R.ok (G.point i) (G.point j) (G.segment i j) (uniformBound A k h) := by
    have H := (G.B j).uniform (good j).1 (good j).2 ij (G.reaches j)
    rwa [G.cut (Nat.le_trans ij (G.reaches j)),G.cut (G.reaches j),G.prod ij (G.reaches j)] at H
  let colors := A.elts.prod A.elts
  obtain ⟨⟨p,x⟩,_,freq⟩ := Selection.often_finite
    (xs := colors.elems)
    (p := fun z i => Returns (A := A) (G.B (i+1)).prod (G.B (i+1)).n z.1 z.2 ∧
        A.signal (A.mul P z.1) z.2 = true)
    (by
      intro n
      obtain ⟨i,hi,p,x,ret,sig⟩ := often n
      exact ⟨i,hi,(p,x),colors.covers _,ret,sig⟩)
  have hits : Round.Often (G.marked p x) := by
    intro n
    obtain ⟨i,hi,ret,_⟩ := freq n
    obtain ⟨j,hj,ret',_⟩ := freq (i+1)
    have first := (G.mark_of_return ret).1
    obtain ⟨l,ml,last⟩ := (G.mark_of_return ret').2
    have ij : (G.B (i+1)).n < (G.B (j+1)).n := by
      rw [G.length (i+1), G.length (j+1)]
      omega
    exact ⟨l,Nat.le_trans (Nat.le_trans (show n ≤ i+1 by omega) (G.reaches _))
      (last _ first ij),ml⟩
  obtain ⟨t,step,seen⟩ := recurring_cuts hits
  obtain ⟨_,_,_,sig⟩ := freq 0
  change R.ok 0 (G.point 0) P b at init
  have pre := cov (Nat.zero_le (t 0))
  rw [(seen 0).1] at pre
  have prele := (G.B (t 0)).le (Nat.zero_le _) (G.reaches (t 0))
  rw [G.cut (Nat.zero_le _),G.cut (G.reaches (t 0))] at prele
  refine R.accept (fun n => G.point (t n)) (fun n => G.lt (step n)) sig
    (R.join (Nat.zero_le _) prele init pre) ?_
  intro n
  have between := cov (Nat.le_of_lt (step n))
  rwa [(seen n).2 _ (step n) (seen (n+1)).1] at between

end Index.Sharp.Block
