import Cost.SizeRegMatrix
import Cost.SizePaintCounts

/-! Numerical bounds for the monitor and for conjunction products. -/
namespace Cost.Size
open Index Index.Factor
open Cost.Prefix
open Pilot Pilot.Finite

abbrev Fits {l : Nat} (B : BTree l) (d : Nat) :=
  B.states ≤ d ∧ B.actions ≤ d ∧ B.digits ≤ d ∧ B.pairs ≤ d

theorem fits_mono {l d b : Nat} {B : BTree l} (h : Fits B d) (le : d ≤ b) : Fits B b :=
  ⟨Nat.le_trans h.1 le,Nat.le_trans h.2.1 le,Nat.le_trans h.2.2.1 le,Nat.le_trans h.2.2.2 le⟩

private theorem top_le {l c h : Nat} (A : Aut (markAlphabet l c).elems.length)
    (le : ∀ q, A.priority q ≤ h) : BMonitor.top A ≤ h := by
  unfold BMonitor.top
  rcases List.mem_cons.mp (List.max_mem (l := BMonitor.palette A) (by simp [BMonitor.palette])) with eq|mem
  · rw [eq]
    exact Nat.zero_le _
  · obtain ⟨q,_,eq⟩ := List.mem_map.mp mem
    rw [← eq]
    exact le q

def monitorSize (q c : Nat) :=
  let v := q * (2^c * 2^c)
  v + v*v + c + q

theorem monitor_fits {l c d : Nat} (A : Aut (markAlphabet l c).elems.length)
    (hs : A.states ≤ d) (hp : ∀ q, A.priority q ≤ d) : Fits (BMonitor.machine A) (monitorSize d c) := by
  have h := Nat.mul_le_mul_right (2^c * 2^c) hs
  have top := top_le A hp
  simp only [Fits,BMonitor.machine,BMonitor.moves,BMonitor.states,Listing.prod_len,Listing.fin_len,
    Listing.arr_len,Listing.bool_len,monitorSize]
  exact ⟨Nat.le_trans h (by omega),Nat.le_trans (Nat.mul_le_mul h h) (by omega),by omega,by omega⟩

theorem monitorSize_major {X : Type 1} {e : X → Store} {n : Nat} {q c : X → Nat}
    (hq : Major e n q) (hc : Major e n c) : Major e n (fun x => monitorSize (q x) (c x)) :=
  let p := (major (constant 2)).pow hc
  let v := hq.mul (p.mul p)
  ((v.add (v.mul v)).add hc).add hq

private theorem product_cap {l : Nat} (A B : BTree l) :
    BTree.Product.cap A B = (2*(A.pairs+1))*(2*(B.pairs+1)) := by
  simp [BTree.Product.cap,Limit.Monitor.symbols,Listing.prod_len,Listing.fin_len]

private theorem memory_mono {a b : Nat} (le : a ≤ b) :
    Limit.memory a ≤ Limit.memory b := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) le
  apply Nat.mul_le_mul _ h
  exact Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) h)

def productStep (n : Nat) :=
  let p := (2*(n+1))*(2*(n+1))
  n*(n*Limit.memory p) + n*n + 2*n + p + (n+1)

theorem productStep_mono {a b : Nat} (le : a ≤ b) : productStep a ≤ productStep b := by
  have h : 2*(a+1) ≤ 2*(b+1) := by omega
  have hp := Nat.mul_le_mul h h
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul le (Nat.mul_le_mul le (memory_mono hp)))
      (Nat.mul_le_mul le le)) (by omega)) hp) (by omega)

theorem productStep_ge (n : Nat) : n+1 ≤ productStep n :=
  Nat.le_add_left ..

theorem product_fits {l d : Nat} {A B : BTree l} (ha : Fits A d) (hb : Fits B d) :
    Fits (BTree.Product.machine A B) (productStep d) := by
  let p := (2*(d+1))*(2*(d+1))
  have cap : BTree.Product.cap A B ≤ p := by
    rw [product_cap]
    apply Nat.mul_le_mul <;> have ha' := ha.2.2.2 <;> have hb' := hb.2.2.2 <;> omega
  have st := Nat.mul_le_mul ha.1 (Nat.mul_le_mul hb.1 (memory_mono cap))
  have act := Nat.mul_le_mul ha.2.1 hb.2.1
  have dig := Nat.add_le_add ha.2.2.1 hb.2.2.1
  simp only [Fits,BTree.Product.machine,BTree.Product.stateList,BTree.Product.moveList,
    Listing.prod_len,Listing.fin_len,Limit.memory_eq]
  change A.states * (B.states * Limit.memory (BTree.Product.cap A B)) ≤ productStep d ∧
    A.actions * B.actions ≤ productStep d ∧ A.digits + B.digits ≤ productStep d ∧
      BTree.Product.cap A B ≤ productStep d
  change _ ≤ d*(d*Limit.memory p) + d*d + 2*d + p + (d+1) ∧
    _ ≤ d*(d*Limit.memory p) + d*d + 2*d + p + (d+1) ∧
    _ ≤ d*(d*Limit.memory p) + d*d + 2*d + p + (d+1) ∧
    _ ≤ d*(d*Limit.memory p) + d*d + 2*d + p + (d+1)
  exact ⟨Nat.le_trans st (by omega),Nat.le_trans act (by omega),by omega,by omega⟩

def productIter : Nat → Nat → Nat
  | 0,n => n
  | d+1,n => productStep (productIter d n)

theorem productIter_ge (d n : Nat) : n ≤ productIter d n := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    exact Nat.le_trans ih (Nat.le_of_succ_le (productStep_ge _))

theorem productIter_height {a b : Nat} (le : a ≤ b) (n : Nat) :
    productIter a n ≤ productIter b n := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact Nat.le_refl _
  | succ b ih =>
    by_cases same : a = b+1
    · exact same ▸ Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_succ_le (productStep_ge _))

theorem productIter_base (d : Nat) {a b : Nat} (le : a ≤ b) :
    productIter d a ≤ productIter d b := by
  induction d with
  | zero => exact le
  | succ d ih => exact productStep_mono ih

theorem clauseProduct_fits {l d : Nat} (xs : List (BTree l)) (pos : 0 < d)
    (bound : ∀ B ∈ xs, Fits B d) : Fits (clauseProduct xs) (productIter xs.length d) := by
  induction xs with
  | nil => exact ⟨pos,pos,Nat.zero_le _,Nat.zero_le _⟩
  | cons B xs ih =>
    have h := bound B (List.mem_cons_self ..)
    have ht := ih (fun B i => bound B (List.mem_cons_of_mem _ i))
    exact product_fits (fits_mono h (productIter_ge ..)) ht

private theorem productStep_builds {X : Type 1} {e : X → Store} {n : Nat} {a : X → Nat}
    (ha : Builds e n a) : Builds e n (fun x => productStep (a x)) :=
  let p := (constant 2).mul ha.succ
  let k := p.mul p
  let bits := (constant 2).pow k
  let m := (bits.pow bits).mul bits
  ((((ha.mul (ha.mul m)).add (ha.mul ha)).add ((constant 2).mul ha)).add k).add ha.succ

theorem productIter_major {X : Type 1} {e : X → Store} {n : Nat} {a b : X → Nat}
    (ha : Major e n a) (hb : Major e n b) : Major e n (fun x => productIter (a x) (b x)) := by
  obtain ⟨a',ba,la⟩ := ha
  obtain ⟨b',bb,lb⟩ := hb
  refine ⟨fun x => productIter (a' x) (b' x),?_,?_⟩
  · exact recursion (fun x d => productIter d (b' x)) (fun _ z _ => productStep z) bb
      (fun k _ => productStep_builds (acc e n k)) (fun _ _ => rfl) ba
  · intro x
    exact Nat.le_trans (productIter_base _ (lb x)) (productIter_height (la x) _)

theorem foldMax_le {T : Type} (xs : List T) (f : T → Nat) {a b : Nat}
    (le : a ≤ b) (bound : ∀ c ∈ xs, f c ≤ b) :
    xs.foldr (fun c m => max (f c) m) a ≤ b := by
  induction xs with
  | nil => exact le
  | cons c xs ih =>
    exact Nat.max_le.mpr ⟨bound c (List.mem_cons_self ..),ih (fun d hd => bound d (List.mem_cons_of_mem _ hd))⟩

end Cost.Size
