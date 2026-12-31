import Cost.MachineFormulaComparison
import Cost.MachineFormulaHard

/-! Generating the varying domain in the comparison by iteration
of the same kind of unary context. Both input lengths may vary in
the fixed basic run. Only the first input is specified by the hole. -/
namespace Cost.Machine.Shape.Five.External
open Row Row.Binary

def free : Scanner (Bool × Bool) :=
  (Unary.free.pull Prod.fst).both (Unary.free.pull Prod.snd)

theorem free_iff : Paired (fun _ _ => True) free := by
  intro w L
  rw [free,Scanner.both_iff,Scanner.pull_iff,Scanner.pull_iff,Unary.free_iff,Unary.free_iff]
  constructor
  · rintro ⟨⟨x,a⟩,j,b⟩
    exact ⟨x,j,trivial,fun i h => Prod.ext (a i h) (b i h)⟩
  · rintro ⟨x,j,_,eq⟩
    exact ⟨⟨x,fun i h => congrArg Prod.fst (eq i h)⟩,⟨j,fun i h => congrArg Prod.snd (eq i h)⟩⟩

variable (p : List Pilot.Op) (m : Nat)

theorem adjust {v : Track (TM.Letter p m)} {x y j L : Nat}
    (init : Initial (TM.system p m) y j L v)
    (test : ∀ i ≤ x, i < L → (TM.system p m).first (v i).1 = decide (i < x)) :
    Initial (TM.system p m) x j L v := by
  have prefixEq (i : Nat) (ix : i ≤ x) (il : i < L) : i < y ↔ i < x := by
    have eq := test i ix il
    change (TM.system p m).first (Machine.data v i) = _ at eq
    rw [init i il,(TM.system p m).init_first] at eq
    simpa using Bool.eq_iff_iff.mp eq
  intro i il
  have eq : i < y ↔ i < x := by
    by_cases ix : i ≤ x
    · exact prefixEq i ix il
    · have := prefixEq x (Nat.le_refl _) (by omega)
      omega
  rw [init i il]
  change TM.column p m (TM.start p m y j) i = TM.column p m (TM.start p m x j) i
  simp only [TM.column_start,eq]

theorem fiber_context (x : Nat) (T : Tree (TM.Letter p m × Bool)) (a : Addr → Bool) :
    Machine.Domain (TM.system p m) T a (fiber x) ↔
      Machine.Domain (TM.system p m) T a (fun _ _ => True) ∧
        UnaryFormula.Extra (TM.system p m) (encode T a) x := by
  rw [UnaryFormula.extra_iff]
  constructor
  · intro dom
    refine ⟨⟨dom.root,fun r l => ?_⟩,?_⟩
    · have ok := dom.rows _ l
      refine ⟨ok.active,?_,ok.ordinary⟩
      intro yes
      obtain ⟨u,v,y,j,_,init⟩ := ok.restart yes
      exact ⟨u,v,y,j,trivial,init⟩
    · intro r l res i _ il
      obtain ⟨_,_,y,j,eq,init⟩ := (dom.rows _ l).restart res
      change y = x at eq
      subst y
      rw [← (TM.system p m).init_first x j i]
      exact congrArg (TM.system p m).first (init i il)
  · rintro ⟨dom,test⟩
    refine ⟨dom.root,fun r l => ?_⟩
    have ok := dom.rows _ l
    refine ⟨ok.active,?_,ok.ordinary⟩
    intro yes
    obtain ⟨u,v,y,j,_,init⟩ := ok.restart yes
    exact ⟨u,v,x,j,rfl,adjust p m init (test r l yes)⟩

theorem fiber_guard (x : Nat) (t : Full (TM.Letter p m)) (g : RawGuard t) :
    (safety (fibers p m x)).Accepts t ↔
      (safety (TM.row p m free)).Accepts t ∧ UnaryFormula.Extra (TM.system p m) t x := by
  have recognize : Recognizes (TM.system p m) (TM.row p m free) (fun _ _ => True) :=
    TM.scanned_iff p m free_iff
  obtain ⟨T,a,loc,rfl⟩ := (structural_iff t).mp ⟨g.1,g.2.1⟩
  rw [encode_safety _ loc,encode_safety _ loc,recognizes_fiber p m x,
    recognize,fiber_context p m]

end Cost.Machine.Shape.Five.External
