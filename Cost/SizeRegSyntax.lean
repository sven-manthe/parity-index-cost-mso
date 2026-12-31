import Cost.SizeReg
import Cost.FixedDecision

namespace Cost.Size
open Index Index.Factor
open Cost.Syntax

namespace Bounded
variable {L : Type}

theorem one (bit : L → Bool) : Bounded 13 (Reg.one bit) := by
  unfold Reg.one
  apply Bounded.congr
  exact (somewhere _).and (((somewhere _).implies (all _)).allLabels Listing.bool)

theorem point {P : (Addr → L × Bool) → Prop} {r : Reg P} {d : Nat} (h : Bounded d r) :
    Bounded (d+20) (Reg.point r) := by
  unfold Reg.point
  apply Bounded.congr
  simpa [Listing.bool_len,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    ((one (Prod.snd (α := L))).and h).ex Listing.bool

theorem eachPoint {P : (Addr → L × Bool) → Prop} {r : Reg P} {d : Nat} (h : Bounded d r) :
    Bounded (d+22) (Reg.eachPoint r) := by
  unfold Reg.eachPoint
  apply Bounded.congr
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h.neg.point.neg

theorem subtree (d : Bool) (x y : L → Bool) : Bounded 4 (Reg.subtree d x y) :=
  (top _).and (edge _)

end Bounded

def weight {V : Type} : {n : Nat} → MSO V n → Nat
  | _,.bot | _,.root _ | _,.singleton _ | _,.subset _ _ | _,.child _ _ _ => 1
  | _,.neg p | _,.ex p => weight p + 1
  | _,.disj p q | _,.conj p q => weight p + weight q + 1

theorem mso {V L : Type} {n : Nat} (p : MSO V n) (look : L → Env V n) :
    Bounded (13 * weight p) (p.compiler look) := by
  induction p generalizing L with
  | bot => exact (Bounded.top _).weaken (Nat.zero_le _)
  | root i => exact (Bounded.top _).weaken (Nat.zero_le _)
  | singleton i => exact (Bounded.one _).congr _
  | subset i j => exact (Bounded.all _).weaken (Nat.zero_le _)
  | child i d j => exact ((Bounded.edge _).congr _).weaken (Nat.zero_le _)
  | neg p ih =>
    exact (ih look).neg.weaken (by simp [weight,Nat.mul_add])
  | disj p q ih jh =>
    exact ((ih look).or (jh look)).weaken (by simp [weight,Nat.mul_add])
  | conj p q ih jh =>
    exact ((ih look).and (jh look)).weaken (by simp [weight,Nat.mul_add])
  | ex p ih =>
    exact ((ih _).ex Listing.bool).weaken (by simp [Listing.bool_len,weight,Nat.mul_add])

theorem large {L : Type} (p : L → Bool) (k : Nat) :
    Bounded (21*k + 2^k + 5) (Syntax.large p k) := by
  unfold Syntax.large
  dsimp only
  apply Bounded.congr
  have oneBound (i : Fin k) := (Bounded.one (fun z : L × (Fin k → Bool) => z.2 i)).and
    (Bounded.all (fun z : L × (Fin k → Bool) => z.2 i = true → p z.1 = true))
  have everyBound := Bounded.every _ oneBound (Listing.fin k)
  have exBound := (everyBound.and (Bounded.all (fun z : L × (Fin k → Bool) =>
    ∀ i j, z.2 i = true → z.2 j = true → i = j))).ex (Listing.arr k Listing.bool)
  apply exBound.weaken
  simp [Listing.arr_len,Listing.bool_len,Listing.fin_len]
  omega

theorem small {L : Type} (p : L → Bool) (k : Nat) :
    Bounded (21*(k+1) + 2^(k+1) + 6) (Syntax.small p k) :=
  (large p (k+1)).neg

end Cost.Size
