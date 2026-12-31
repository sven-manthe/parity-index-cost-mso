import Index.Automaton

/-! Simultaneous pumping for a correct guide. A subtree copy restarts at
the cycle entrance whenever its projected address reaches the cycle exit.
A branch departing from the resulting spine projects to an original branch
after a finite prefix. The spine itself has the two maxima of the cycle. -/

namespace Index.Aut
open Factor

private def unfoldAddr {S : Type} (root : S) (next : S → Addr → Bool → S) :
    Addr → S
  | [] => root
  | d :: u => next (unfoldAddr root next u) u.reverse d

private theorem unfoldAddr_snoc {S : Type} (root : S) (next : S → Addr → Bool → S)
    (u : Addr) (d : Bool) :
    unfoldAddr root next (u ++ [d]).reverse = next (unfoldAddr root next u.reverse) u d := by
  simp [List.reverse_append, unfoldAddr]

variable {l : Nat} {A B : Aut l}

/-- The guide and the whole target assignment determine children recursively. -/
theorem exists_guided (g : A.Guide B) (t : InputTree l) (β : B.Assignment) :
    ∃ α, Guided g t α β := by
  let next := fun q u d => g.out q (t u) (β u) (β (u ++ [false])) (β (u ++ [true])) d
  exact ⟨fun u => unfoldAddr g.start next u.reverse, rfl, unfoldAddr_snoc g.start next⟩

open Factor.Odd (pref)

private def redirect (u v : Addr) (w : Addr) : Addr := if w = v then u else w

private def pumpMap (u v : Addr) (w : Addr) : Addr :=
  unfoldAddr ([] : Addr) (fun x _ d => redirect u v (x ++ [d])) w.reverse

private theorem pumpMap_snoc (u v w : Addr) (d : Bool) :
    pumpMap u v (w ++ [d]) = redirect u v (pumpMap u v w ++ [d]) :=
  unfoldAddr_snoc ..

private theorem redirect_value {S : Type} {u v : Addr} (f : Addr → S)
    (same : f u = f v) (w : Addr) : f (redirect u v w) = f w := by
  by_cases h : w = v <;> simp [redirect, h, same]

private theorem pump_legal {t : InputTree l} {β : B.Assignment}
    (leg : B.Legal t β) {u v : Addr} (same : β u = β v) :
    B.Legal (t ∘ pumpMap u v) (β ∘ pumpMap u v) := by
  refine ⟨leg.1, fun w => ?_⟩
  simp only [Function.comp_apply, pumpMap_snoc, redirect_value β same]
  exact leg.2 (pumpMap u v w)

private theorem pump_guided {g : A.Guide B} {t : InputTree l} {α : A.Assignment}
    {β : B.Assignment} (run : Guided g t α β) {u v : Addr}
    (aSame : α u = α v) (bSame : β u = β v) :
    Guided g (t ∘ pumpMap u v) (α ∘ pumpMap u v) (β ∘ pumpMap u v) := by
  refine ⟨run.1, fun w d => ?_⟩
  simp only [Function.comp_apply, pumpMap_snoc, redirect_value α aSame, redirect_value β bSame]
  exact run.2 (pumpMap u v w) d

private theorem pref_get {S : Type} (f : Nat → S) {i j : Nat} (h : i < j) :
    (pref f j)[i]'(by simpa using h) = f i := by
  simp

private theorem prefix_snoc_ne {δ : Word.Ray} {j b : Nat} (hj : j < b)
    {d : Bool} (hd : d ≠ δ j) : ¬ (pref δ j ++ [d]) <+: pref δ b := by
  intro h
  have eq := h.getElem (i := j) (by simp)
  have he := pref_get δ hj
  rw [he] at eq
  have left : (pref δ j ++ [d])[j] = d := by
    rw [List.getElem_append_right (by simp)]
    simp
  exact hd (left.symm.trans eq)

private def phase (a b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if phase a b n + 1 = b then a else phase a b n + 1

private theorem phase_lt {a b : Nat} (hab : a < b) (n : Nat) : phase a b n < b := by
  induction n with
  | zero => simpa [phase] using Nat.zero_lt_of_lt hab
  | succ n ih =>
    simp only [phase]
    split <;> omega

private theorem phase_before {a b : Nat} (hab : a < b) (n : Nat) (hn : n < a) :
    phase a b n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [phase, ih (by omega), ite_eq_right (by omega)]

private theorem phase_ge {a b : Nat} (hab : a < b) (n : Nat) (hn : a ≤ n) :
    a ≤ phase a b n := by
  induction n with
  | zero => simpa [phase] using hn
  | succ n ih =>
    simp only [phase]
    split
    · omega
    · by_cases h : a ≤ n
      · have := ih h
        omega
      · have eq := phase_before hab n (by omega)
        omega

private theorem phase_advance {a b n k : Nat} (h : phase a b n + k < b) :
    phase a b (n+k) = phase a b n + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have eq := ih (by omega)
    rw [Nat.add_succ, phase, eq, ite_eq_right (by omega)]
    omega

private theorem phase_recurs {a b j : Nat} (ha : a ≤ j) (hb : j < b) (n : Nat) :
    ∃ i ≥ n, phase a b i = j := by
  have lt := phase_lt (show a < b by omega) n
  by_cases h : phase a b n ≤ j
  · have eq : phase a b n + (j-phase a b n) = j := by omega
    exact ⟨n+(j-phase a b n), by omega, (phase_advance (by omega)).trans eq⟩
  · let k := b-1-phase a b n
    have eq : phase a b n + k = b-1 := by dsimp [k]; omega
    have far : phase a b (n+k) = b-1 := (phase_advance (by omega)).trans eq
    have reset : phase a b (n+k+1) = a := by
      simp [phase,far,show b - 1 + 1 = b by omega]
    have next : phase a b (n+k+1+(j-a)) = j := by
      rw [phase_advance (by rw [reset]; omega), reset]
      omega
    exact ⟨n+k+1+(j-a), by omega, next⟩

private theorem pump_spine {δ : Word.Ray} {a b : Nat} (n : Nat) :
    pumpMap (pref δ a) (pref δ b) (pref (fun i => δ (phase a b i)) n) =
      pref δ (phase a b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Odd.pref_succ, pumpMap_snoc, ih, ← Odd.pref_succ]
    have iff : pref δ (phase a b n + 1) = pref δ b ↔ phase a b n + 1 = b :=
      ⟨fun h => by simpa using congrArg List.length h, fun h => congrArg (pref δ) h⟩
    by_cases h : phase a b n + 1 = b <;> simp [phase, redirect, iff, h]

private theorem maxEven_shift_iff (f : Nat → Nat) (k : Nat) :
    MaxEven (fun i => f (k+i)) ↔ MaxEven f := by
  constructor
  · intro h
    obtain ⟨e,he,recurs,n,upper⟩ := h
    refine ⟨e,he,?_,k+n,?_⟩
    · intro l
      obtain ⟨i,hi,eq⟩ := recurs l
      exact ⟨k+i,by omega,eq⟩
    · intro i hi
      simpa [show k+(i-k) = i by omega] using upper (i-k) (by omega)
  · intro h
    obtain ⟨e,he,recurs,n,upper⟩ := h
    refine ⟨e,he,?_,n,fun i hi => upper _ (by omega)⟩
    intro l
    obtain ⟨i,hi,eq⟩ := recurs (k+l)
    exact ⟨i-k,by omega,by simpa [show k+(i-k) = i by omega] using eq⟩

/-- A first differing direction enters a side subtree that cannot reach the cycle exit. -/
private theorem leaves_spine {δ η : Word.Ray} {a b k : Nat}
    (hab : a < b)
    (earlier : ∀ i < k, η i = δ (phase a b i))
    (diff : η k ≠ δ (phase a b k)) :
    ∃ x : Addr, ∀ n,
      pumpMap (pref δ a) (pref δ b) (pref η (k+1+n)) =
        x ++ pref (fun i => η (k+1+i)) n := by
  have eqPref : pref η k = pref (fun i => δ (phase a b i)) k := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [pref_get η (by simpa using hi), pref_get _ (by simpa using hj)]
    exact earlier i (by simpa using hi)
  let x := pref δ (phase a b k) ++ [η k]
  have noPrefix : ¬ x <+: pref δ b := prefix_snoc_ne (phase_lt hab k) diff
  refine ⟨x,?_⟩
  intro n
  induction n with
  | zero =>
    simp only [Nat.add_zero]
    rw [Odd.pref_succ, pumpMap_snoc, eqPref, pump_spine]
    change redirect _ _ x = x ++ []
    simp [redirect, show x ≠ pref δ b from fun h => noPrefix ⟨[], by simp [h]⟩]
  | succ n ih =>
    rw [Nat.add_succ, Odd.pref_succ, pumpMap_snoc, ih, Odd.pref_succ, List.append_assoc]
    change redirect _ _ (x ++ _) = x ++ _
    apply ite_eq_right
    intro eq
    exact noPrefix ⟨_, eq⟩

private theorem pref_extended (x : Addr) (η : Word.Ray) (n : Nat) :
    pref (fun i => if i < x.length then x[i]! else η (i-x.length)) (x.length+n) =
      x ++ pref η n := by
  rw [Odd.pref_add]
  congr 1
  · apply List.ext_getElem (by simp)
    intro i hi hj
    rw [pref_get _ (by simpa using hi)]
    simp [hj, getElem!_pos]
  · congr 1
    funext i
    simp

private theorem first_hit {P : Nat → Prop} (someHit : ∃ k, P k) :
    ∃ k, P k ∧ ∀ i < k, ¬ P i := by
  classical
  obtain ⟨k,hk⟩ := someHit
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases earlier : ∃ i < k, P i
    · obtain ⟨i,hi,hit⟩ := earlier
      exact ih i hi hit
    · exact ⟨k,hk,fun i hi hit => earlier ⟨i,hi,hit⟩⟩

private theorem pump_accepting {t : InputTree l} {β : B.Assignment}
    (acc : B.Accepting t β) {δ : Word.Ray} {a b e : Nat} (hab : a < b)
    (same : β (pref δ a) = β (pref δ b))
    (even : e % 2 = 0)
    (hit : ∃ j, a ≤ j ∧ j < b ∧ B.priority (β (pref δ j)) = e)
    (upper : ∀ j, a ≤ j → j < b → B.priority (β (pref δ j)) ≤ e) :
    B.Accepting (t ∘ pumpMap (pref δ a) (pref δ b))
      (β ∘ pumpMap (pref δ a) (pref δ b)) := by
  classical
  refine ⟨pump_legal acc.1 same, fun η => ?_⟩
  by_cases eq : η = fun i => δ (phase a b i)
  · subst η
    refine ⟨e,even,?_,a,?_⟩
    · intro n
      obtain ⟨j,ha,hb,hj⟩ := hit
      obtain ⟨i,hi,eq⟩ := phase_recurs ha hb n
      exact ⟨i,hi,by simp [pump_spine,eq,hj]⟩
    · intro i hi
      simpa [pump_spine] using upper _ (phase_ge hab i hi) (phase_lt hab i)
  · have existsDiff : ∃ k, η k ≠ δ (phase a b k) := by
      by_cases h : ∃ k, η k ≠ δ (phase a b k)
      · exact h
      · exfalso
        exact eq (funext fun k => Classical.byContradiction fun hk => h ⟨k,hk⟩)
    obtain ⟨k,hdiff,hfirst⟩ := first_hit existsDiff
    have earlier (i : Nat) (hi : i < k) : η i = δ (phase a b i) :=
      Classical.byContradiction (hfirst i hi)
    obtain ⟨x,hx⟩ := leaves_spine hab earlier hdiff
    let ext : Word.Ray := fun i =>
      if i < x.length then x[i]! else η (k+1+(i-x.length))
    have orig := (maxEven_shift_iff _ x.length).mpr (acc.2 ext)
    apply (maxEven_shift_iff _ (k+1)).mp
    have addrEq (n : Nat) : pref ext (x.length+n) =
        pumpMap (pref δ a) (pref δ b) (pref η (k+1+n)) := by
      rw [hx]
      exact pref_extended x (fun i => η (k+1+i)) n
    simpa only [Function.comp_apply, addrEq] using orig

/-- A nonempty section of a common branch cannot close a state-pair cycle
when the source maximum is odd and the target maximum is even. -/
theorem no_odd_even_cycle {g : A.Guide B} {t : InputTree l} {α : A.Assignment}
    {β : B.Assignment} (cg : Correct g) (acc : B.Accepting t β)
    (run : Guided g t α β) {δ : Word.Ray} {a b p e : Nat} (hab : a < b)
    (sa : α (pref δ a) = α (pref δ b)) (sb : β (pref δ a) = β (pref δ b))
    (odd : p % 2 = 1) (even : e % 2 = 0)
    (hitA : ∃ j, a ≤ j ∧ j < b ∧ A.priority (α (pref δ j)) = p)
    (upperA : ∀ j, a ≤ j → j < b → A.priority (α (pref δ j)) ≤ p)
    (hitB : ∃ j, a ≤ j ∧ j < b ∧ B.priority (β (pref δ j)) = e)
    (upperB : ∀ j, a ≤ j → j < b → B.priority (β (pref δ j)) ≤ e) : False := by
  let f := pumpMap (pref δ a) (pref δ b)
  have accepts : A.Accepting (t ∘ f) (α ∘ f) :=
    cg _ _ _ (pump_accepting acc hab sb even hitB upperB) (pump_guided run sa sb)
  obtain ⟨q,hq,qr,n,qu⟩ := accepts.2 (fun i => δ (phase a b i))
  simp only [Function.comp_apply, f, pump_spine] at qr qu
  obtain ⟨j,ha,hb,hj⟩ := hitA
  obtain ⟨k,hk,eqk⟩ := phase_recurs ha hb n
  have pq : p ≤ q := by simpa [eqk,hj] using qu k hk
  obtain ⟨i,hi,eqi⟩ := qr a
  have qp : q ≤ p := by simpa [eqi] using upperA _ (phase_ge hab i hi) (phase_lt hab i)
  omega

private theorem pigeon {m n : Nat} (f : Nat → Nat) (bounded : ∀ i < m, f i < n)
    (large : n < m) : ∃ i j, i < j ∧ j < m ∧ f i = f j := by
  induction n generalizing m f with
  | zero => have := bounded 0 (by omega); omega
  | succ n ih =>
    let c := f (m-1)
    by_cases hit : ∃ i < m-1, f i = c
    · obtain ⟨i,hi,eq⟩ := hit
      exact ⟨i,m-1,hi,by omega,eq⟩
    · let g := fun i => if f i < c then f i else f i - 1
      have avoid (i : Nat) (hi : i < m-1) : f i ≠ c :=
        fun e => hit ⟨i,hi,e⟩
      have hg (i : Nat) (hi : i < m-1) : g i < n := by
        have hfi := bounded i (by omega)
        have hc : c < n+1 := bounded (m-1) (by omega)
        have hn := avoid i hi
        dsimp [g]
        split <;> omega
      obtain ⟨i,j,hij,hj,eq⟩ := ih g hg (by omega)
      have vi := avoid i (by omega)
      have vj := avoid j hj
      dsimp [g] at eq
      split at eq <;> split at eq <;> exact ⟨i,j,hij,by omega,by omega⟩

private theorem pair_injective {a b : Nat} {s s' : Fin a} {t t' : Fin b}
    (h : s.val * b + t.val = s'.val * b + t'.val) : s = s' ∧ t = t' := by
  have hb : 0 < b := Nat.zero_lt_of_lt t.isLt
  have hdiv := congrArg (· / b) h
  have hmod := congrArg (· % b) h
  simp [Nat.add_comm (s.val*b), Nat.add_comm (s'.val*b), Nat.add_mul_div_right,
    Nat.div_eq_of_lt t.isLt, Nat.div_eq_of_lt t'.isLt, hb] at hdiv
  simp [Nat.add_mod, Nat.mod_eq_of_lt t.isLt, Nat.mod_eq_of_lt t'.isLt] at hmod
  exact ⟨Fin.ext hdiv,Fin.ext hmod⟩

private theorem block_start_lt {S : Type} (blocks : List (List S))
    (nonempty : ∀ b ∈ blocks, b ≠ []) (l : List S) {i j : Nat}
    (hij : i < j) (hj : j ≤ blocks.length) :
    (l ++ (blocks.take i).flatten).length < (l ++ (blocks.take j).flatten).length := by
  have monotone (i j : Nat) (h : i ≤ j) :
      (l ++ (blocks.take i).flatten).length ≤ (l ++ (blocks.take j).flatten).length := by
    have split := List.take_append_drop i (blocks.take j)
    rw [List.take_take, Nat.min_eq_left h] at split
    rw [← split, List.flatten_append]
    simp
  have eq := List.take_succ_eq_append_getElem (l := blocks) (i := i) (by omega)
  have hn := List.length_pos_iff.mpr (nonempty blocks[i] (List.mem_of_getElem rfl))
  have inc : (l ++ (blocks.take i).flatten).length <
      (l ++ (blocks.take (i+1)).flatten).length := by
    rw [eq, List.flatten_append]
    simp
    omega
  exact Nat.lt_of_lt_of_le inc (monotone _ _ (by omega))

private theorem block_prefix {S : Type} (l : List S) (blocks : List (List S)) (r : List S) (i : Nat) :
    (l ++ (blocks.take i).flatten) <+: (l ++ blocks.flatten ++ r) := by
  refine ⟨(blocks.drop i).flatten ++ r,?_⟩
  rw [List.append_assoc, ← List.append_assoc (as := (blocks.take i).flatten),
    ← List.flatten_append, List.take_append_drop, ← List.append_assoc]

private theorem prefix_range {S : Type} {x y w : List S} (p : x ++ y <+: w)
    {i : Nat} (hi : x.length ≤ i) (hj : i < (x ++ y).length) :
    ∃ h : i < w.length, w[i]'h ∈ y := by
  refine ⟨Nat.lt_of_lt_of_le hj p.length_le,?_⟩
  rw [← p.getElem hj, List.getElem_append_right hi]
  exact List.mem_of_getElem rfl

private theorem prefix_at {S : Type} {x y w : List S} (p : x ++ y <+: w) {z : S} (hz : z ∈ y) :
    ∃ i, ∃ hi : i < w.length, x.length ≤ i ∧ i < (x ++ y).length ∧ w[i]'hi = z := by
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem hz
  have h : x.length+j < (x++y).length := by simp; omega
  refine ⟨x.length+j,Nat.lt_of_lt_of_le h p.length_le,by omega,h,?_⟩
  rw [← p.getElem h,List.getElem_append_right (by omega)]
  simpa using eq

private theorem take_dirs {S : Type} [Inhabited S] (w : List S) {i : Nat} (hi : i ≤ w.length) :
    w.take i = pref (fun j => w[j]!) i := by
  apply List.ext_getElem (by simp [List.length_take, Nat.min_eq_left hi])
  intro j hj hk
  rw [pref_get _ (by simpa using hk), List.getElem_take, getElem!_pos]

/-- Simultaneous pumping gives the source/target state product as a uniform
factor bound along every history of the guided assignment. -/
theorem pumping {g : A.Guide B} {t : InputTree l} {α : A.Assignment}
    {β : B.Assignment} (cg : Correct g) (acc : B.Accepting t β)
    (run : Guided g t α β) {G : Factor.Game} {s : Factor.Tree G}
    {w : Factor.History G}
    (path : ∀ i (hi : i < w.length), w[i].1.1 = (w.map (Factor.Word.direction s)).take i)
    (src : ∀ z ∈ w, Factor.source s z = A.priority (α z.1.1))
    (tgt : ∀ z ∈ w, Factor.target z = B.priority (β z.1.1)) :
    Factor.Safe s (A.states * B.states) w := by
  intro p e left right blocks odd even cut good
  let δ : Word.Ray := fun i => (w.map (Factor.Word.direction s))[i]!
  have addr (i : Nat) (hi : i < w.length) : w[i].1.1 = pref δ i :=
    (path i hi).trans (take_dirs _ (by simpa using Nat.le_of_lt hi))
  have sColor (i : Nat) (hi : i < w.length) :
      A.priority (α (pref δ i)) = Factor.source s w[i] := by
    rw [← addr i hi]
    exact (src _ (List.mem_of_getElem rfl)).symm
  have tColor (i : Nat) (hi : i < w.length) :
      B.priority (β (pref δ i)) = Factor.target w[i] := by
    rw [← addr i hi]
    exact (tgt _ (List.mem_of_getElem rfl)).symm
  have nonempty (v : History G) (hv : v ∈ blocks) : v ≠ [] := by
    obtain ⟨z,hz,_⟩ := (good v hv).1.1
    exact fun eq => by simp [eq] at hz
  let start := fun i => (left ++ (blocks.take i).flatten).length
  have pre (i : Nat) : (left ++ (blocks.take i).flatten) <+: w := by
    rw [cut]
    exact block_prefix left blocks right i
  let x := fun i => α (pref δ (start i))
  let y := fun i => β (pref δ (start i))
  let f := fun i => (x i).val * B.states + (y i).val
  have bound (i : Nat) : f i < A.states * B.states := by
    have le := Nat.mul_le_mul_right B.states (Nat.succ_le_of_lt (x i).isLt)
    rw [Nat.succ_mul] at le
    have lt := (y i).isLt
    dsimp [f]
    omega
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨i,j,hij,hj,eq⟩ := pigeon f (fun i _ => bound i) large
  obtain ⟨sa,sb⟩ := pair_injective eq
  have lt : start i < start j := block_start_lt blocks nonempty left hij (by omega)
  have split : blocks.take j = blocks.take i ++ (blocks.take j).drop i := by
    have sp := List.take_append_drop i (blocks.take j)
    rwa [List.take_take, Nat.min_eq_left (by omega), eq_comm] at sp
  have inside (k : Nat) (ha : start i ≤ k) (hb : k < start j) :
      ∃ hk : k < w.length, ∃ v ∈ blocks, w[k]'hk ∈ v := by
    have prefW := pre j
    rw [split,List.flatten_append,← List.append_assoc] at prefW
    have hlen : (left ++ (blocks.take i).flatten ++ ((blocks.take j).drop i).flatten).length =
        start j := by
      change _ = (left ++ (blocks.take j).flatten).length
      rw [List.append_assoc]
      exact congrArg (fun v => (left ++ v).length)
        (List.flatten_append.symm.trans (congrArg List.flatten split.symm))
    obtain ⟨hk,mem⟩ := prefix_range prefW ha (by rw [hlen]; exact hb)
    obtain ⟨v,hv,hm⟩ := List.mem_flatten.mp mem
    exact ⟨hk,v,List.mem_of_mem_take (List.mem_of_mem_drop hv),hm⟩
  have firstSplit := List.take_succ_eq_append_getElem (l := blocks) (i := i) (by omega)
  have firstPrefix : (left ++ (blocks.take i).flatten ++ blocks[i]) <+: w := by
    have h := pre (i+1)
    rw [firstSplit,List.flatten_append,← List.append_assoc] at h
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using h
  have firstHit {z : Step G} (hz : z ∈ blocks[i]) :
      ∃ k, ∃ hk : k < w.length, start i ≤ k ∧ k < start j ∧ w[k]'hk = z := by
    obtain ⟨k,hk,hlo,hhi,eq⟩ := prefix_at firstPrefix hz
    refine ⟨k,hk,hlo,?_,eq⟩
    have len : (left ++ (blocks.take i).flatten ++ blocks[i]).length = start (i+1) := by
      change _ = (left ++ (blocks.take (i+1)).flatten).length
      rw [firstSplit,List.flatten_append,← List.append_assoc]
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    have le : start (i+1) ≤ start j := by
      by_cases h : i+1 = j
      · exact Nat.le_of_eq (congrArg start h)
      · exact Nat.le_of_lt (block_start_lt blocks nonempty left (by omega) (by omega))
    omega
  obtain ⟨gp,ge⟩ := good blocks[i] (List.mem_of_getElem rfl)
  refine no_odd_even_cycle cg acc run lt sa sb odd even ?_ ?_ ?_ ?_
  · obtain ⟨z,hz,hp⟩ := gp.1
    obtain ⟨k,hk,hlo,hhi,eq⟩ := firstHit hz
    exact ⟨k,hlo,hhi,by rw [sColor k hk,eq,hp]⟩
  · intro k hlo hhi
    obtain ⟨hk,v,hv,hm⟩ := inside k hlo hhi
    rw [sColor k hk]
    exact (good v hv).1.2 _ hm
  · obtain ⟨z,hz,he⟩ := ge.1
    obtain ⟨k,hk,hlo,hhi,eq⟩ := firstHit hz
    exact ⟨k,hlo,hhi,by rw [tColor k hk,eq,he]⟩
  · intro k hlo hhi
    obtain ⟨hk,v,hv,hm⟩ := inside k hlo hhi
    rw [tColor k hk]
    exact (good v hv).2.2 _ hm

end Index.Aut
