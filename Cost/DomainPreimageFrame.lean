import Cost.DomainPreimageStem

/-! One shared stem and one whole transition at the split, followed
by two independent arms. Record both segment maxima. -/
namespace Index.Domain.Encoding.Preimage
open Factor Lower
variable {l : Nat} (A : Aut l) (F : Encoding.Frame l)

def turn (b : Bool) := b != F.swap
theorem twice (b) : turn F (turn F b) = b := by
  unfold turn
  cases F.swap <;> cases b <;> rfl

def path (d : Bool) := way F.stem ++ turn F d :: way (F.arm (turn F d))
theorem path_pos (d) : path F d ≠ [] := by simp [path]

def branch (q : A.Q) (x : Bool → A.Q) (m : Bool → Nat) :=
  (table A F.stem q).any fun r =>
    (List.finRange A.states).any fun y =>
      (List.finRange A.states).any fun z =>
        A.delta F.label r.1 y z &&
        [false,true].all fun b =>
          (table A (F.arm b) (if b then z else y)).any fun v =>
            decide (v.1 = x (turn F b) ∧ max r.2 (max (A.priority r.1) v.2) = m (turn F b))

theorem branch_iff (q : A.Q) (x : Bool → A.Q) (m : Bool → Nat) :
    branch A F q x m ↔
      ∃ (r : A.Q) (n : Nat) (y : Bool → A.Q), (r,n) ∈ table A F.stem q ∧
        A.delta F.label r (y false) (y true) ∧
        ∀ b, ∃ p, (x (turn F b),p) ∈ table A (F.arm b) (y b) ∧
          max n (max (A.priority r) p) = m (turn F b) := by
  simp only [branch,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r,n⟩,h,y,z,a,k⟩
    refine ⟨r,n,fun b => if b then z else y,h,a,fun b => ?_⟩
    obtain ⟨⟨c,p⟩,u,e,v⟩ := k b (by cases b <;> simp)
    change c = _ at e
    subst c
    exact ⟨p,u,v⟩
  · rintro ⟨r,n,y,h,a,k⟩
    refine ⟨(r,n),h,y false,y true,a,fun b _ => ?_⟩
    obtain ⟨p,u,v⟩ := k b
    refine ⟨(_,p),?_,rfl,v⟩
    cases b <;> exact u

def splitTree (t : Bool → InputTree l) (b : Bool) :=
  fill (F.arm b) (t (turn F b))

theorem branch_read (s : Piece A) (q : A.Q) (t : Bool → InputTree l)
    (ok : Done A q s) (eq : labels A s = F.plug t) :
    (∀ d, labels A (below s (path F d)) = t d) ∧
    branch A F q (fun d => (s (path F d)).2) (fun d => sweep (pr A s) (path F d)) := by
  let v := way F.stem
  let r := below s v
  obtain ⟨read,first⟩ := table_read A F.stem s q _ ok eq
  have lab (b) : labels A (below r [b]) = splitTree F t b := by
    change below (labels A (below s (way F.stem))) [b] = _
    rw [read]
    cases b <;> rfl
  have more (b) := table_read A (F.arm b) (below r [b]) (r [b]).2 (t (turn F b))
    (subdone A (subdone A ok v) [b]) (lab b)
  constructor
  · intro d
    rw [path,below_append]
    exact ((more (turn F d)).1.trans (congrArg t (twice F d)))
  · refine (branch_iff ..).mpr ⟨_,_,fun b => (r [b]).2,first,?_,?_⟩
    · have a : (s v).1 = F.label := by
        have h := congrFun read []
        simpa [labels,below,v,graft] using h
      rw [← a]
      exact ok.2.1 (v.length+1) v (by omega)
    · intro b
      dsimp only [path]
      rw [twice,sweep_append]
      refine ⟨_,(more b).2,?_⟩
      rw [sweep]
      simp only [below,pr,List.append_nil]
      rfl

structure Box (q : A.Q) (x : Bool → A.Q) (m : Bool → Nat) where
  op : (Bool → Piece A) → Piece A
  label : ∀ s, labels A (op s) = F.plug (fun d => labels A (s d))
  root : ∀ s, Above A q (op s)
  recover : ∀ s d, below (op s) (path F d) = s d
  high : ∀ s d, sweep (pr A (op s)) (path F d) = m d
  safe : ∀ s n, (∀ d, Above A (x d) (s d)) → (∀ d, Safe A (s d) n) → Safe A (op s) (n+1)
  same : ∀ n s t, (∀ d, Same n (s d) (t d)) → Same (n+1) (op s) (op t)
  follow : ∀ p δ a s, Bad A p δ → Visits δ a → below p a = op s → ∃ d, Visits δ (a++path F d)

theorem box {q : A.Q} {x : Bool → A.Q} {m : Bool → Nat} (ok : branch A F q x m) :
    Nonempty (Box A F q x m) := by
  obtain ⟨r,n,y,start,step,each⟩ := (branch_iff ..).mp ok
  obtain ⟨C,cPath,cPeak,cLabel⟩ := table_pipe A start
  have arms (b) : ∃ D : Pipe A (y b) (x (turn F b)), D.path = way (F.arm b) ∧
      max n (max (A.priority r) D.peak) = m (turn F b) ∧
      ∀ p, labels A (D.fill p) = fill (F.arm b) (labels A p) := by
    obtain ⟨p,mem,high⟩ := each b
    obtain ⟨D,a,k,z⟩ := table_pipe A mem
    exact ⟨D,a,by rwa [k],z⟩
  obtain ⟨D,arm⟩ := Classical.axiomOfChoice arms
  let fork (s : Bool → Piece A) : Piece A := graft (F.label,r)
    ((D false).fill (s (turn F false))) ((D true).fill (s (turn F true)))
  have down (s b) : below (fork s) [b] = (D b).fill (s (turn F b)) := by
    cases b <;> rfl
  refine ⟨⟨fun s => C.fill (fork s),?_,fun _ => C.root _ rfl,?_,?_,?_,?_,?_⟩⟩
  · intro s
    rw [cLabel,Frame.plug]
    congr 1
    rw [← (arm false).2.2,← (arm true).2.2]
    funext u; rcases u with _|⟨_|_,u⟩ <;> rfl
  · intro s d
    rw [path,← cPath,below_append,C.recover,← (arm _).1]
    change below (fork s) ([_] ++ _) = _
    rw [below_append,down,(D _).recover,twice]
  · intro s d
    rw [path,← cPath,sweep_append,C.high,cPeak]
    change max _ (sweep (pr A (below (C.fill (fork s)) C.path)) _) = _
    rw [C.recover,sweep]
    change max _ (max (A.priority r) (sweep (pr A (below (fork s) [turn F d])) _)) = _
    rw [down,← (arm _).1,(D _).high,(arm _).2.1,twice]
  · intro s j roots safe
    apply C.safe (fork s) rfl
    have top (b) := (D b).root (s (turn F b)) (roots _)
    rintro (_|⟨b,v⟩) short
    · unfold Above at top
      rw [← top false,← top true] at step
      exact step
    · cases b
      · exact (D false).safe _ (roots _) _ (safe _) v (by simpa using short)
      · exact (D true).safe _ (roots _) _ (safe _) v (by simpa using short)
  · intro j s t agree
    apply C.same
    rintro (_|⟨b,v⟩) short
    · rfl
    · cases b
      · exact (D false).same j _ _ (agree _) v (by simpa using short)
      · exact (D true).same j _ _ (agree _) v (by simpa using short)
  · intro p δ a s bad visit eq
    have mid := C.follow p δ a (fork s) bad visit eq
    let b := δ (a++C.path).length
    have v : Visits δ (a++C.path++[b]) := mid.next
    have e : below p (a++C.path++[b]) = (D b).fill (s (turn F b)) := by
      rw [below_append,below_append,eq,C.recover,down]
    have h := (D b).follow _ _ _ _ bad v e
    refine ⟨turn F b,?_⟩
    rw [path,twice,← cPath,← (arm b).1]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

end Index.Domain.Encoding.Preimage
