import Index.Factor

/-! The parity implication in the converse of Proposition guide.
Only the sequence of priority pairs matters. -/
namespace Index.Factor

/-- Descend through the finite palette until the remaining upper bound
is itself attained arbitrarily late. -/
private theorem recurrent_max (f : Nat → Nat) (b : Nat)
    (bound : ∃ n, ∀ i ≥ n, f i ≤ b) :
    ∃ p, (∀ n, ∃ i ≥ n, f i = p) ∧ ∃ n, ∀ i ≥ n, f i ≤ p := by
  induction b with
  | zero =>
    obtain ⟨n,hn⟩ := bound
    refine ⟨0,fun m => ?_,n,hn⟩
    exact ⟨max m n,Nat.le_max_left _ _,Nat.eq_zero_of_le_zero (hn _ (Nat.le_max_right _ _))⟩
  | succ b ih =>
    by_cases recurs : ∀ n, ∃ i ≥ n, f i = b+1
    · exact ⟨b+1,recurs,bound⟩
    simp at recurs
    obtain ⟨k,skip⟩ := recurs
    obtain ⟨n,hn⟩ := bound
    apply ih
    refine ⟨max n k,fun i hi => ?_⟩
    have := hn i (by omega)
    have := skip i (by omega)
    omega

private theorem attains_interval {α : Type} {π : Nat → α} {f : α → Nat}
    {a m i p : Nat} (bound : ∀ j ≥ a, f (π j) ≤ p)
    (left : a ≤ i) (right : i < a+m) (eq : f (π i) = p) :
    attains f ((List.range' a m).map π) p := by
  constructor
  · have mem : i ∈ List.range' a m :=
      List.mem_range'.mpr ⟨i-a,by omega,by simp; omega⟩
    exact ⟨π i,List.mem_map_of_mem mem,eq⟩
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    obtain ⟨k,_,rfl⟩ := List.mem_range'.mp hj
    exact bound _ (Nat.le_add_right _ _)

variable {G : Game} {t : Tree G} {π : Nat → Step G}

/-- Starting beyond all larger priorities, cut consecutive factors after
seeing both maxima, in either order. The endpoint remains available as
the start of the next factor. -/
private theorem adjacent_factors {p e a : Nat}
    (pr : ∀ n, ∃ i ≥ n, source t (π i) = p)
    (er : ∀ n, ∃ i ≥ n, target (π i) = e)
    (pb : ∀ i ≥ a, source t (π i) ≤ p)
    (eb : ∀ i ≥ a, target (π i) ≤ e) (k : Nat) :
    ∃ n ≥ a, ∃ bs : List (History G), bs.length = k ∧
      (List.range n).map π = (List.range a).map π ++ bs.flatten ∧
      ∀ w ∈ bs, attains (source t) w p ∧ attains target w e := by
  induction k with
  | zero => exact ⟨a,Nat.le_refl _,[],rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨n,hn,bs,len,cut,good⟩ := ih
    obtain ⟨i,hi,pi⟩ := pr n
    obtain ⟨j,hj,ej⟩ := er n
    let m := max i j + 1 - n
    let w := (List.range' n m).map π
    refine ⟨n+m,by omega,bs ++ [w],by simp [len],?_,?_⟩
    · rw [List.range_add,List.map_append,cut,List.flatten_append,List.flatten_singleton,
        List.append_assoc,← List.range'_eq_map_range]
    · intro u hu
      rcases List.mem_append.mp hu with old|last
      · exact good u old
      · cases List.mem_singleton.mp last
        exact ⟨attains_interval (fun r hr => pb r (by omega)) hi (by omega) pi,
          attains_interval (fun r hr => eb r (by omega)) hj (by omega) ej⟩

/-- A fixed cap on all completed prefixes and even target parity imply
even source parity. This makes no assumption on move legality. -/
theorem parity_transfer {h : Nat} (safe : ∀ n, Safe t h ((List.range n).map π))
    (par : Parity π) :
    ∃ p, p % 2 = 0 ∧ (∀ n, ∃ i ≥ n, source t (π i) = p) ∧
      ∃ n, ∀ i ≥ n, source t (π i) ≤ p := by
  have bounded : ∀ i, source t (π i) ≤ G.colors :=
    fun i => Nat.le_of_lt (G.source _ _ _).isLt
  obtain ⟨p,pr,n,pb⟩ := recurrent_max (fun i => source t (π i)) G.colors
    ⟨0,fun i _ => bounded i⟩
  obtain ⟨e,even,er,m,eb⟩ := par
  refine ⟨p,?_,pr,n,pb⟩
  apply Classical.byContradiction
  intro odd
  obtain ⟨r,_,bs,len,cut,good⟩ := adjacent_factors (a := max n m) pr er
    (fun i hi => pb i (by omega)) (fun i hi => eb i (by omega)) (h+1)
  have := safe r p e _ [] bs (by omega) even (by rw [List.append_nil]; exact cut) good
  omega

end Index.Factor
