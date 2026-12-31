import Cost.PilotLang
import Cost.PilotVariable

namespace Cost.Computation
open Index Pilot Pilot.Tree.Joint Pilot.Games

variable {X : Type 1} {e : X → Store} {n : Nat} {l : X → Nat}
    {A B : ∀ x, Table (l x)}

private theorem sum_size {l : Nat} (U V : Aut l) :
    (Reg.sum U V).elems.length = U.states + V.states := by
  simp [Reg.sum]

private theorem sum_read_left {l : Nat} (U V : Aut l) (q : (Reg.sum U V).Id)
    (h : q.val < U.states) :
    (Reg.sum U V).read q = .inl ⟨q.val,h⟩ := by
  change (((List.finRange U.states).map Sum.inl ++ (List.finRange V.states).map Sum.inr)[q.val]'(by simpa only [Reg.sum] using q.isLt)) = _
  rw [List.getElem_append_left (by simpa using h)]
  simp

private theorem sum_read_right {l : Nat} (U V : Aut l) (q : (Reg.sum U V).Id)
    (h : U.states ≤ q.val) :
    (Reg.sum U V).read q = .inr ⟨q.val-U.states,by have hq : q.val < U.states + V.states := (sum_size U V) ▸ q.isLt; omega⟩ := by
  change (((List.finRange U.states).map Sum.inl ++ (List.finRange V.states).map Sum.inr)[q.val]'(by simpa only [Reg.sum] using q.isLt)) = _
  rw [List.getElem_append_right (by simpa using h)]
  simp

private theorem initial_codes (t : Builds e n (fun x => table (A x))) :
    Listed e n (fun x => (A x).initial.map Fin.val) :=
  t.tail.tail.head.congr (by intro; simp only [table,head,tail,select_pair])

private theorem priority_codes (t : Builds e n (fun x => table (A x))) :
    Listed e n (fun x => (A x).priority.toList) :=
  t.tail.tail.tail.head.congr (by intro; simp only [table,head,tail,select_pair])

private theorem transition_codes (t : Builds e n (fun x => table (A x))) :
    Listed e n (fun x => (A x).transitions.map tuple) :=
  t.tail.tail.tail.tail.congr (by intro; simp only [table,tail,select_pair])


private def shifted {l n : Nat} (c : Nat) (q : Fin n × Fin l × Fin n × Fin n) :=
    pair (c + q.1.val) (pair q.2.1.val (pair (c + q.2.2.1.val) (c + q.2.2.2.val)))

private theorem sum_val_left {l : Nat} (U V : Aut l) (q : (Reg.sum U V).Id)
    (a : U.Q) (h : (Reg.sum U V).read q = .inl a) : q.val = a.val := by
  by_cases cut : q.val < U.states
  · have eq := (sum_read_left U V q cut).symm.trans h
    exact congrArg Fin.val (Sum.inl.inj eq)
  · have eq := (sum_read_right U V q (Nat.le_of_not_gt cut)).symm.trans h
    cases eq

private theorem sum_val_right {l : Nat} (U V : Aut l) (q : (Reg.sum U V).Id)
    (b : V.Q) (h : (Reg.sum U V).read q = .inr b) : q.val = U.states + b.val := by
  by_cases cut : q.val < U.states
  · have eq := (sum_read_left U V q cut).symm.trans h
    cases eq
  · have eq := (sum_read_right U V q (Nat.le_of_not_gt cut)).symm.trans h
    have e : q.val - U.states = b.val := congrArg Fin.val (Sum.inr.inj eq)
    omega

private theorem delta_sum {l : Nat} (U V : Table l) (a : Fin l)
    (q i j : (Reg.sum U.read V.read).Id) :
    (pair q.val (pair a.val (pair i.val j.val)) ∈
      U.transitions.map tuple ++ V.transitions.map (shifted U.states)) ↔
    Reg.rule U.read V.read a ((Reg.sum U.read V.read).read q)
      ((Reg.sum U.read V.read).read i) ((Reg.sum U.read V.read).read j) = true := by
  constructor
  · simp only [List.mem_append,List.mem_map]
    rintro (⟨⟨r,b,s,t⟩,hm,eq⟩|⟨⟨r,b,s,t⟩,hm,eq⟩)
    · simp only [tuple, pair_eq] at eq
      obtain ⟨qr,ab,is,jt⟩ := eq
      have eb : b = a := Fin.ext ab
      subst b
      rw [sum_read_left U.read V.read q (qr ▸ r.isLt),
        sum_read_left U.read V.read i (is ▸ s.isLt),
        sum_read_left U.read V.read j (jt ▸ t.isLt)]
      simpa only [Reg.rule,Table.read,decide_eq_true_eq,
        show (⟨q.val,qr ▸ r.isLt⟩ : Fin U.states) = r from Fin.ext qr.symm,
        show (⟨i.val,is ▸ s.isLt⟩ : Fin U.states) = s from Fin.ext is.symm,
        show (⟨j.val,jt ▸ t.isLt⟩ : Fin U.states) = t from Fin.ext jt.symm]
        using hm
    · simp only [shifted, pair_eq] at eq
      obtain ⟨qr,ab,is,jt⟩ := eq
      have eb : b = a := Fin.ext ab
      subst b
      have hq : U.states ≤ q.val := by omega
      have hi : U.states ≤ i.val := by omega
      have hj : U.states ≤ j.val := by omega
      rw [sum_read_right U.read V.read q hq,
        sum_read_right U.read V.read i hi,
        sum_read_right U.read V.read j hj]
      have er : (⟨q.val-U.states,by have := r.isLt; omega⟩ : Fin V.states) = r :=
        Fin.ext (by change q.val-U.states = r.val; omega)
      have es : (⟨i.val-U.states,by have := s.isLt; omega⟩ : Fin V.states) = s :=
        Fin.ext (by change i.val-U.states = s.val; omega)
      have et : (⟨j.val-U.states,by have := t.isLt; omega⟩ : Fin V.states) = t :=
        Fin.ext (by change j.val-U.states = t.val; omega)
      simpa only [Reg.rule,Table.read,decide_eq_true_eq,er,es,et] using hm
  · cases hr : (Reg.sum U.read V.read).read q with
    | inl r =>
      cases hs : (Reg.sum U.read V.read).read i <;>
        cases ht : (Reg.sum U.read V.read).read j <;> simp only [Reg.rule,Bool.false_eq_true, false_implies]
      intro h
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(r,a,_,_),of_decide_eq_true h,by
        simp [tuple,sum_val_left U.read V.read q r hr,
          sum_val_left U.read V.read i _ hs,sum_val_left U.read V.read j _ ht]⟩))
    | inr r =>
      cases hs : (Reg.sum U.read V.read).read i <;>
        cases ht : (Reg.sum U.read V.read).read j <;> simp only [Reg.rule,Bool.false_eq_true, false_implies]
      intro h
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(r,a,_,_),of_decide_eq_true h,by
        simp [shifted,Table.read,sum_val_right U.read V.read q r hr,
          sum_val_right U.read V.read i _ hs,sum_val_right U.read V.read j _ ht]⟩))

theorem unionBuild (ta : Builds e n (fun x => table (A x)))
    (tb : Builds e n (fun x => table (B x))) :
    Builds e n (fun x => table (Table.write (Reg.union (A x).read (B x).read))) := by
  have sa := Pilot.Finite.countStates ta
  have sb := Pilot.Finite.countStates tb
  have ini := append (initial_codes ta)
    (maps (fun x => (B x).initial) (fun _ => Fin.val)
      (fun x q => (A x).states + q.val) (initial_codes tb) (fun _ h _ v => (h sa).add v))
  have clr := append (priority_codes ta) (priority_codes tb)
  have trans := append (transition_codes ta)
    (maps (fun x => (B x).transitions) (fun _ => tuple)
      (fun x q => shifted (A x).states q) (transition_codes tb) (by
        intro Y d m p h q t
        have hq := t.head
        have ha := t.tail.head
        have hi := t.tail.tail.head
        have hj := t.tail.tail.tail
        simp only [tuple,head,tail,select_pair] at hq ha hi hj
        exact ((h sa).add hq).pair (ha.pair (((h sa).add hi).pair ((h sa).add hj)))))
  apply writeVar _ (Pilot.Finite.alphabet ta) ((sa.add sb).congr (by intro x; exact (sum_size (A x).read (B x).read).symm))
  · intro Y d m p h q v
    apply ((h ini).lookup v).congr
    intro y
    rw [lookup_eq]
    change (decide _).toNat = (Reg.good _ _ ((Reg.sum _ _).read (q y))).toNat
    by_cases cut : (q y).val < (A (p y)).states
    · rw [sum_read_left (A (p y)).read (B (p y)).read (q y) cut]
      simp only [Reg.good,Table.read,List.mem_append,List.mem_map]
      congr 2
      apply propext
      constructor
      · rintro (⟨a,ha,eq⟩|⟨b,hb,eq⟩)
        · have he : a = (⟨(q y).val,cut⟩ : Fin (A (p y)).states) := Fin.ext eq
          exact he ▸ ha
        · omega
      · intro h
        exact .inl ⟨_,h,rfl⟩
    · rw [sum_read_right (A (p y)).read (B (p y)).read (q y) (Nat.le_of_not_gt cut)]
      simp only [Reg.good,Table.read,List.mem_append,List.mem_map]
      congr 2
      apply propext
      constructor
      · rintro (⟨a,ha,eq⟩|⟨b,hb,eq⟩)
        · have := a.isLt
          omega
        · have equ : b = (⟨(q y).val - (A (p y)).states,by
                have hq : (q y).val < (A (p y)).states + (B (p y)).states :=
                  (sum_size (A (p y)).read (B (p y)).read) ▸ (q y).isLt
                omega⟩ : Fin (B (p y)).states) := Fin.ext (by change b.val = (q y).val - (A (p y)).states; omega)
          exact equ ▸ hb
      · intro h
        exact .inr ⟨_,h,by change (A (p y)).states + ((q y).val - (A (p y)).states) = (q y).val; omega⟩
  · intro Y d m p h q v
    apply ((h clr).atIndex v).congr
    intro y
    rw [priority_eq _ _ (by
      have := (q y).isLt
      simpa [Reg.union,sum_size,Table.read] using this)]
    change _ = Reg.pr _ _ ((Reg.sum _ _).read (q y))
    by_cases cut : (q y).val < (A (p y)).states
    · rw [sum_read_left (A (p y)).read (B (p y)).read (q y) cut,List.getElem_append_left (by simpa using cut),Vector.getElem_toList]
      rfl
    · rw [sum_read_right (A (p y)).read (B (p y)).read (q y) (Nat.le_of_not_gt cut),List.getElem_append_right (by simpa using Nat.le_of_not_gt cut),Vector.getElem_toList]
      simp
      rfl
  · intro Y d m p h a q i j va vq vi vj
    apply ((h trans).lookup (vq.pair (va.pair (vi.pair vj)))).congr
    intro y
    rw [lookup_eq]
    change (decide _).toNat = (Reg.rule _ _ (a y) ((Reg.sum _ _).read (q y))
      ((Reg.sum _ _).read (i y)) ((Reg.sum _ _).read (j y))).toNat
    apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff.trans (delta_sum (A (p y)) (B (p y)) (a y) (q y) (i y) (j y))

variable {k : X → Nat} {P Q : ∀ x, Track (k x) → Prop}

theorem Lang.or (r : Lang e n P) (s : Lang e n Q) :
    Lang e n (fun x t => P x t ∨ Q x t) := by
  obtain ⟨A,a,ha⟩ := r
  obtain ⟨B,b,hb⟩ := s
  refine ⟨fun x => Table.write (Reg.union (A x).read (B x).read),unionBuild a b,?_⟩
  intro x t
  rw [← Table.accepts_iff,Table.read_write,Reg.union_iff,Table.accepts_iff,Table.accepts_iff,ha,hb]

theorem Lang.neg (r : Lang e n P) : Lang e n (fun x t => ¬ P x t) := by
  obtain ⟨A,a,h⟩ := r
  obtain ⟨B,b,j⟩ := complement a
  exact ⟨B,b,fun x t => (j x t).trans (not_congr (h x t))⟩

theorem Lang.and (r : Lang e n P) (s : Lang e n Q) :
    Lang e n (fun x t => P x t ∧ Q x t) :=
  ((r.neg.or s.neg).neg).congr (by
    classical
    intro x t
    simp)

end Cost.Computation
