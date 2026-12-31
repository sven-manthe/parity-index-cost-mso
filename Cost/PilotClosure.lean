import Cost.PilotSafetyHard

/-! Closure under total unary machine subroutines. Simulate until
halt, then count the initial ones of the unary result. This lets
the arithmetic exclusions use the reductions on the very same codes. -/
namespace Cost.Computation
open Pilot Machine

theorem seek (f : Nat → Nat) (test : Nat → Nat → Bool)
    (prog : ∀ {Y : Type} {e : Y → Store} {n} {a b : Y → Nat}, Builds e n a → Builds e n b →
      Tests e n (fun y => test (a y) (b y)))
    (more : ∀ x i, i ≤ f x → (test x i = true ↔ i < f x)) : Unary f := by
  intro k hk
  have x : Builds (fun s : Store => s) (k+1) (fun s => s 0) := proj (i := 0) (by omega)
  have j : Builds (fun s : Store => s) (k+1) (fun s => s k) := proj (i := k) (by omega)
  obtain ⟨c,run⟩ := prog x j _ (Nat.le_refl _)
  let loop := Cmd.loop (k+1) (.seq (.inc k) c)
  refine ⟨.seq (clear k) (.seq c loop),?_⟩
  intro a s hs
  have aux (i : Nat) (le : i ≤ f a) (u : Store) (keep : Keep k s u) (idx : u k = i) :
      ∃ v, Pilot.Run (.seq c loop) u v ∧ Keep k s v ∧ v k = f a := by
    generalize diff : f a - i = d
    induction d generalizing i u with
    | zero =>
      have eq : i = f a := by omega
      subst eq
      obtain ⟨v,h,g,t⟩ := run u u (by intro; intro; rfl)
      have done : test a (f a) = false := Bool.eq_false_iff.mpr (by intro bad; exact Nat.lt_irrefl _ ((more _ _ (Nat.le_refl _)).mp bad))
      dsimp only at t
      rw [keep 0 hk,hs 0 (by decide),idx,done] at t
      exact ⟨v,.seq h (.stop t),keep.trans (g.weaken (by omega)),(g k (by omega)).trans idx⟩
    | succ d ih =>
      have hi : i < f a := by omega
      obtain ⟨v,h,g,t⟩ := run u u (by intro; intro; rfl)
      dsimp only at t
      rw [keep 0 hk,hs 0 (by decide),idx,(more a i (by omega)).mpr hi] at t
      have pres : Keep k s (put v k (v k+1)) := by
        intro z hz
        rw [away (by omega),g z (by omega),keep z hz]
      obtain ⟨w,r,ret,ans⟩ := ih (i+1) hi _ pres (by rw [here,g k (by omega),idx]) (by omega)
      cases r with | seq path rest =>
        exact ⟨w,.seq h (.again (by rw [t]; decide) (.seq .inc path) rest),ret,ans⟩
  obtain ⟨w,h,r⟩ := aux 0 (Nat.zero_le _) (put s k 0) (by intro i hi; rw [away (by omega)]) (by simp)
  exact ⟨w,.seq (clear_run ..) h,r⟩

private theorem least_false (p : Nat → Bool) (k : Nat) (h : p k = false) :
    ∃ i, p i = false ∧ ∀ j < i, p j = true := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases b : ∃ j < k, p j = false
    · obtain ⟨j,l,g⟩ := b
      exact ih j l g
    · exact ⟨k,h,fun j l => by cases g : p j with | true => rfl | false => exact False.elim (b ⟨j,l,g⟩)⟩

open Machine.Sim in
theorem unary_iff {f : Nat → Nat} : Computable f ↔ Unary f := by
  refine ⟨?_,fun h => h.machine⟩
  rintro ⟨m,hm,p,run⟩
  let z x t := iterate (tick m (program p)) (beginCode m x 0 0) t
  let more x t := !(decide (len (program p) ≤ head (z x t)))
  have final (x) : ∃ t, more x t = false ∧ ∀ j < t, more x j = true := by
    obtain ⟨u,_,_,path,_⟩ := run x
    have eq : input (fun y _ => y) 1 x = arguments x 0 0 := by
      funext i
      cases i with
      | zero => rfl
      | succ i => simp [input,arguments]
    rw [eq] at path
    obtain ⟨t,h⟩ := reaches_iterate path (by simp [step])
    have same := (iterate_correct (begin_correct m x 0 0) p t).1
    rw [beginAt,h _ (Nat.le_refl _)] at same
    exact least_false _ t (by simp only [more,z,same]; simp [program,len_ok])
  obtain ⟨time,ok⟩ := Classical.axiomOfChoice final
  have clock : Unary time := by
    apply seek time more
    · intro Y e n x t a b
      have st := iterate_build (constant m) (constant (program p))
        (start_build (constant m) a (constant 0) (constant 0)) b
      exact ((constant (len (program p))).le st.head).neg
    · intro x i le
      rcases Nat.eq_or_lt_of_le le with h|h
      · rw [h,(ok x).1]; simp
      · simp [(ok x).2 i h,h]
  let read x j := bit (drop (head (priority (tail (z x (time x))) 1)) j)
  apply seek f read
  · intro Y e n x j a b
    have tm := Projection.DomainCode.compose (f := id) x a clock
    have st := iterate_build (constant m) (constant (program p))
      (start_build (constant m) a (constant 0) (constant 0)) tm
    exact bits ((st.tail.atIndex (constant 1)).head.drop b)
  intro x i _
  obtain ⟨u,_,ans,path,stop⟩ := run x
  have eq : input (fun y _ => y) 1 x = arguments x 0 0 := by
    funext j
    cases j with
    | zero => rfl
    | succ j => simp [input,arguments]
  rw [eq] at path
  have state := iterate_correct (begin_correct m x 0 0) p (time x)
  have last : step p (iterate (advance p) (beginAt m x 0 0) (time x)) = none := by
    have h := (ok x).1
    simp only [more,z,state.1] at h
    simp only [Bool.not_eq_false',decide_eq_true_eq,program,len_ok,List.length_map] at h
    simp [step,h]
  have value := (state.2 ⟨1,hm⟩).pos i
  rw [beginAt,deterministic (iterate_reaches p _ (time x)) path last stop] at value
  change bit (drop (head (priority (tail (z x (time x))) 1)) i) = true ↔ _
  rw [value]
  simp [Pilot.encode,Pilot.unary,ans]

theorem preimage {P : Problem} {f : Nat → Nat} (h : SigmaOne P) (c : Computable f) :
    SigmaOne (fun x => P (f x)) := by
  obtain ⟨Q,d,e⟩ := h
  obtain ⟨a,test⟩ := Sim.tag d
  refine ⟨fun x _ t => Sim.found (pair a (f x)) 0 t = true,?_,
    fun x => (e _).trans (test (f x) 0).symm⟩
  have x : Builds Sim.testEnv 3 (fun y => y.1) :=
    (proj (i := 0) (by decide)).congr (by intro; rfl)
  have t : Builds Sim.testEnv 3 (fun y => y.2.2) :=
    (proj (i := 2) (by decide)).congr (by intro; rfl)
  have app := Projection.DomainCode.compose (f := id) Prod.fst x (unary_iff.mp c)
  have found := Sim.found_build ((constant a).pair app) (constant 0) t
  unfold Decides
  simpa using found.machine

theorem no_complement {P : Problem} (h : Complete SigmaOne P) :
    ¬ SigmaOne (fun x => ¬ P x) := by
  obtain ⟨f,c,g⟩ := h.2 _ Sim.single_complete.1
  intro s
  apply Sim.complement_not_sigma
  have eq : (fun x => ¬ P (f x)) = (fun x => ¬ Sim.single x) :=
    funext fun _ => propext (not_congr (g _))
  exact eq ▸ preimage s c

theorem no_recognizer {P : Problem} (h : Complete PiTwo P) : ¬ SigmaOne P := by
  obtain ⟨f,c,g⟩ := h.2 _ Sim.all_complete.1
  intro s
  apply Sim.all_not_sigma
  have eq : (fun x => P (f x)) = Sim.all := funext fun _ => propext (g _)
  exact eq ▸ preimage s c

theorem undecidable :
    ¬ DecidableProblem finite ∧ ¬ DecidableProblem domination ∧ ¬ DecidableProblem equivalence :=
  ⟨fun d => no_complement finite_complete (Sim.sigma_of_decider d).2,
    fun d => no_recognizer domination_complete (Sim.sigma_of_decider d).1,
    fun d => no_recognizer equivalence_complete (Sim.sigma_of_decider d).1⟩

open Syntax in
theorem no_cutoff {l : List Bool} (sub : [false,true,false,true].Sublist l)
    (B : Nat → Nat) (c : Computable B) :
    ∃ p : Formula.Closed, Blocks.InOrder l p ∧ Embed.Finite p ∧
      ¬ p.eval (B (code p)) Formula.blank := by
  classical
  apply Classical.byContradiction
  intro no
  apply no_complement (fragment_complete sub)
  suffices d : DecidableProblem (fragment l) from (Sim.sigma_of_decider d).2
  apply decide1
  intro Y e n z h
  have cap := Projection.DomainCode.compose (f := id) z h (unary_iff.mp c)
  apply ((Grammar.order_program l (constant 0) h).and (cap_test h cap)).congr
  intro x
  constructor
  · rintro ⟨⟨p,g,eq⟩,t⟩
    rw [← eq,atCap_code] at t
    exact ⟨p,eq,g,_,t⟩
  · rintro ⟨p,eq,g,t⟩
    refine ⟨⟨p,g,eq⟩,p,eq,?_⟩
    rw [← eq]
    exact Classical.byContradiction (fun u => no ⟨p,g,t,u⟩)

open Syntax in
theorem no_budget {l : List Bool} (sub : [false,true,false,true].Sublist l)
    (B : Nat → Nat) (c : Computable B) :
    ∃ p : Formula.Closed, Blocks.InOrder l p ∧ Embed.Finite p ∧
      ¬ p.eval (B (word p).length) Formula.blank := by
  have x : Unary (fun y => y) := proj (i := 0) (by decide)
  have b := Projection.DomainCode.compose (f := id) len x.len (unary_iff.mp c)
  simpa only [code,len_ok] using no_cutoff sub _ b.machine

end Cost.Computation
