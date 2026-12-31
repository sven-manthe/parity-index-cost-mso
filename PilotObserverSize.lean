import PilotTypes
import Index.Guide.Complement
import Index.Thresholds

/-! A uniform machine bound for the sizes and priorities of the
guidable complement. We count entries even when listings repeat. -/
namespace Pilot.Finite
open Index Index.Sharp Index.Sharp.Engine Index.Guide Index.Listing

def ctrl (m r : Nat) := (m * (m+1)^m)^r
def moves (m r : Nat) := (2^(m*m))^r
def regs (m r : Nat) := m*m*r+1

variable {X : Type} (A : Alg X)

private theorem option_len {Y : Type} (s : Listing Y) :
    s.option.elems.length = s.elems.length + 1 := by simp [Listing.option]

theorem cascade_states (r : Nat) :
    (cascade A r).states.elems.length = ctrl A.elts.elems.length r := by
  induction r with
  | zero => simp [cascade,bottom,ctrl]
  | succ r ih =>
    simp only [cascade,layer,prod_len,func_len,option_len,ih,ctrl,Nat.pow_succ']

theorem cascade_choices (r : Nat) :
    (cascade A r).choices.elems.length = moves A.elts.elems.length r := by
  induction r with
  | zero => simp [cascade,bottom,moves]
  | succ r ih =>
    simp only [cascade,layer,prod_len,func_len,bool_len,ih,moves,Nat.pow_succ']

theorem cascade_counters (r : Nat) :
    (cascade A r).counters.elems.length = regs A.elts.elems.length r := by
  induction r with
  | zero => simp [cascade,bottom,regs]
  | succ r ih =>
    simp only [cascade,layer,List.length_append,List.length_map,prod_len,ih,regs,Nat.mul_succ]
    omega

private theorem next_color (D : Engine A) (r : Nat)
    (ih : ∀ q y u, (D.step q y u).2.1 ≤ 2*r) (q : D.Ctrl) (y : A.M) (u : D.Move)
    (o : Layer.Out A) : (D.drive q y u o).2.1 ≤ 2*(r+1) := by
  cases o with
  | none =>
    change Layer.flag A _ _ _ ≤ _
    unfold Layer.flag
    split
    · omega
    split <;> omega
  | some p =>
    obtain ⟨z,c⟩ := p
    change (D.step q.2 z u.2).2.1 + 2 ≤ _
    exact Nat.add_le_add_right (ih ..) _

theorem cascade_color (r : Nat) :
    ∀ q y u, ((cascade A r).step q y u).2.1 ≤ 2*r := by
  induction r with
  | zero => intro q y u; exact Nat.zero_le _
  | succ r ih =>
    intro q y u
    exact next_color A (cascade A r) r ih q y u
      (Layer.emit A (r+1) q.1 y u.1)

variable {l h : Nat}

theorem top_le (T : WordTable l)
    (bound : ∀ i w j, T.priority i w j ≤ h) : B.top T ≤ h := by
  let p := 0 :: (((Listing.fin T.states).prod ((Listing.fin l).prod (.fin T.states))).elems.map
    (fun z => T.priority z.1 z.2.1 z.2.2))
  have hp : p ≠ [] := by simp [p]
  change p.max hp ≤ h
  rcases List.mem_cons.mp (List.max_mem hp) with e|mem
  · rw [e]; exact Nat.zero_le _
  · obtain ⟨z,_,e⟩ := List.mem_map.mp mem
    rw [← e]
    exact bound ..

private theorem sat_size (D : Trans (Fin l)) [DecidableEq D.C] (k : Nat) :
    (Saturated.make D k).states.get.elems.length =
      D.states.elems.length * (k+2)^D.counters.elems.length := by
  change (D.states.prod (D.counters.func (.fin (k+2)))).elems.length = _
  rw [prod_len,func_len,fin_len]

theorem obs_size (T : WordTable l) :
    (observer T).states.get.elems.length =
      ctrl (matrixCount T) (matrixCount T) *
      ((model T).bound 0 + 2)^regs (matrixCount T) (matrixCount T) := by
  rw [matrixCount_eq]
  letI : DecidableEq (model T).machine.C :=
    Saturated.regEq (model T).alg (model T).alg.elts.elems.length
  refine (sat_size (model T).machine ((model T).bound 0)).trans ?_
  have st : (model T).machine.states.elems.length = _ :=
    cascade_states (model T).alg (model T).alg.elts.elems.length
  have ct : (model T).machine.counters.elems.length = _ :=
    cascade_counters (model T).alg (model T).alg.elts.elems.length
  rw [st,ct]

theorem obs_color (T : WordTable l) (q : (observer T).Q) (x : Fin l) :
    (observer T).priority q x ≤ 2 * matrixCount T := by
  rw [matrixCount_eq]
  exact cascade_color (model T).alg _ q.1 ((model T).alg.letter x)
    (Saturated.move (model T).machine ((model T).bound 0) q x)

def letters (l q : Nat) := l * ((((2^q)^q)^q) * 2)

private theorem letters_size (Y : Aut l) :
    (Response.letters Y).elems.length = letters l Y.states := by
  simp only [Response.letters,Response.rows,prod_len,arr_len,bool_len,fin_len,letters]

private theorem tree_size (Y : Aut l) (D : Observer (Response.letters Y).elems.length) :
    (Response.tree Y D).states =
      D.states.get.elems.length * letters l Y.states + 1 := by
  change (Response.edges Y D).elems.length = _
  rw [Response.edges,option_len,prod_len,fin_len,← letters_size Y]

private theorem tree_color (Y : Aut l) (D : Observer (Response.letters Y).elems.length)
    (le : ∀ q x, D.priority q x ≤ h) (i : (Response.tree Y D).Q) :
    (Response.tree Y D).priority i ≤ h := by
  change Response.priority Y D i ≤ h
  unfold Response.priority
  split
  · exact Nat.zero_le _
  · exact le ..

def matrices (q h : Nat) := 2^(q*(h+1)*q)

def count (l q m : Nat) := ctrl m m * (q*2+2)^regs m m * letters l q + 1

/-- Upper bound on both the state count and the largest priority of
the guidable complement of a q-state input with priorities at most h. -/
def comp (l q h : Nat) :=
  let m := matrices q h
  count l q m + 2*m

private theorem matr_le (Y : Aut l) (le : ∀ i, Y.priority i ≤ h) :
    matrixCount (Response.test Y) ≤ matrices Y.states h := by
  have b := top_le (Response.test Y) (h := h) (fun i _ _ => le i)
  change 2^(Y.states * ((B.top (Response.test Y)+1) * 3^0) * Y.states) ≤ _
  rw [Nat.pow_zero,Nat.mul_one]
  exact Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ b)))

theorem comp_eq (Y : Aut l) :
    (guidableComplement.build Y).states = count l Y.states (matrixCount (Response.test Y)) := by
  have b : (model (Response.test Y)).bound 0 = Y.states * 2 := by
    change B.bound (Response.test Y) 0 = _
    simp only [B.bound,B.colors,prod_len,fin_len,arr_len,bool_len,Response.test,
      Nat.pow_zero,Nat.one_mul]
  change (Response.tree Y (observer (Response.test Y))).states = _
  rw [tree_size,obs_size,b]
  rfl

private theorem count_mono {m t : Nat} (l q : Nat) (le : m ≤ t) (pos : 0 < t) :
    count l q m ≤ count l q t := by
  have sq : m*m ≤ t*t := Nat.mul_le_mul le le
  have r : regs m m ≤ regs t t := Nat.add_le_add_right (Nat.mul_le_mul sq le) 1
  have p : (m+1)^m ≤ (t+1)^t := Nat.le_trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ le) m) (Nat.pow_le_pow_right (by omega) le)
  have c : ctrl m m ≤ ctrl t t := Nat.le_trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul le p) m)
    (Nat.pow_le_pow_right (Nat.mul_pos pos (Nat.pow_pos (by omega))) le)
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.mul_le_mul c (Nat.pow_le_pow_right (by omega : 0 < q*2+2) r))) 1

theorem comp_le (Y : Aut l) (le : ∀ i, Y.priority i ≤ h) :
    (guidableComplement.build Y).states ≤ comp l Y.states h := by
  rw [comp_eq]
  exact Nat.le_trans
    (count_mono l Y.states (matr_le Y le) (Nat.pow_pos (by decide : 2 > 0)))
    (Nat.le_add_right ..)

theorem comp_color (Y : Aut l) (le : ∀ i, Y.priority i ≤ h) :
    ∀ i, (guidableComplement.build Y).priority i ≤ comp l Y.states h := by
  intro i
  have b := tree_color Y (observer (Response.test Y)) (obs_color (Response.test Y)) i
  exact Nat.le_trans b (Nat.le_trans (Nat.mul_le_mul_left 2 (matr_le Y le))
    (Nat.le_add_left ..))

section Computation
variable {Z : Type u} {e : Z → Store} {n : Nat} {a b c : Z → Nat}

theorem ctrl_builds (p : Builds e n a) (q : Builds e n b) :
    Builds e n (fun z => ctrl (a z) (b z)) :=
  (p.mul (p.succ.pow p)).pow q

theorem moves_builds (p : Builds e n a) (q : Builds e n b) :
    Builds e n (fun z => moves (a z) (b z)) :=
  ((constant 2).pow (p.mul p)).pow q

theorem regs_builds (p : Builds e n a) (q : Builds e n b) :
    Builds e n (fun z => regs (a z) (b z)) :=
  ((p.mul p).mul q).succ

theorem comp_builds (p : Builds e n a) (q : Builds e n b) (h : Builds e n c) :
    Builds e n (fun z => comp (a z) (b z) (c z)) := by
  have m : Builds e n (fun z => matrices (b z) (c z)) :=
    (constant 2).pow ((q.mul h.succ).mul q)
  have d : Builds e n (fun z => letters (a z) (b z)) :=
    p.mul (((((constant 2).pow q).pow q).pow q).mul (constant 2))
  have obs := (ctrl_builds m m).mul
    (((q.mul (constant 2)).add (constant 2)).pow (regs_builds m m))
  exact (obs.mul d).succ.add ((constant 2).mul m)
end Computation
end Pilot.Finite

#print axioms Pilot.Finite.cascade_states
#print axioms Pilot.Finite.cascade_choices
#print axioms Pilot.Finite.cascade_counters
#print axioms Pilot.Finite.cascade_color
#print axioms Pilot.Finite.top_le
#print axioms Pilot.Finite.comp_eq
#print axioms Pilot.Finite.comp_le
#print axioms Pilot.Finite.comp_color
#print axioms Pilot.Finite.comp_builds

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Pilot.Finite.cascade_states,
                ``Pilot.Finite.cascade_choices,
                ``Pilot.Finite.cascade_counters,
                ``Pilot.Finite.cascade_color,
                ``Pilot.Finite.top_le,
                ``Pilot.Finite.comp_eq,
                ``Pilot.Finite.comp_le,
                ``Pilot.Finite.comp_color,
                ``Pilot.Finite.comp_builds] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
