import Cost.PilotLang

/-! Relational bounded recursion. Only the specified invariant must
be maintained. A table implementing a language does not need to be
chosen canonically. -/
namespace Cost.Computation
open Pilot
open Cost.Projection.DomainCode (compose)

variable {X : Type 1} {e : X → Store} {n : Nat}

def Makes (e : X → Store) (n : Nat) (R : X → Nat → Prop) :=
  ∃ f, Builds e n f ∧ ∀ x, R x (f x)

theorem restrict {Y : Type 1} (a : Y → X) : Access e n (e ∘ a) n a := by
  intro _ h
  exact h.pull a (Nat.le_refl _) (by intro _ _ _; rfl)

theorem loop {w g : X → Nat} (h : Builds (fun x _ => w x) 1 g) (R : X → Nat → Nat → Prop)
    (base : Makes (fun x _ => w x) 1 (fun x => R x 0))
    (step : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X),
      Builds d m (fun y => w (p y)) →
      ∀ (i z : Y → Nat), Builds d m i → Builds d m z → (∀ y, i y < g (p y)) →
      (∀ y, R (p y) (i y) (z y)) → Makes d m (fun y => R (p y) (i y+1))) :
    Makes (fun x _ => w x) 1 (fun x => R x (g x)) := by
  obtain ⟨a,ba,ini⟩ := base
  let Y := Σ x, Σ j : Fin (g x), {z // R x j.val z}
  let key (y : Y) := pair (w y.1) (pair y.2.1.val y.2.2.val)
  let d : Y → Store := fun y _ => key y
  have raw : Builds d 1 key := proj (i := 0) (by decide)
  have incl := raw.head
  have bi := raw.tail.head
  have bz := raw.tail.tail
  simp only [key,head,tail,select_pair] at incl bi bz
  obtain ⟨f,bf,next⟩ := step Sigma.fst incl _ _ bi bz (fun y => y.2.1.isLt)
    (fun y => y.2.2.property)
  let wrap (x : X) (j : Fin (g x)) (z : {a // R x (min j.val (g x)) a}) : Y :=
    ⟨x,j,⟨z.val,by simpa only [Nat.min_eq_left (Nat.le_of_lt j.isLt)] using z.property⟩⟩
  let v (x : X) : (j : Nat) → {z // R x (min j (g x)) z} :=
    Nat.rec (motive := fun j => {z // R x (min j (g x)) z})
      ⟨a x,by simpa using ini x⟩ (fun j prev => by
        by_cases small : j < g x
        · let y := wrap x ⟨j,small⟩ prev
          exact ⟨f y,by rw [Nat.min_eq_left small]; exact next y⟩
        · have eq : min (j+1) (g x) = min j (g x) := by omega
          exact ⟨prev.val,by rw [eq]; exact prev.property⟩)
  let z x j := (v x j).val
  refine ⟨_,bounded z h ba ?_,fun x => by simpa [z] using (v x (g x)).property⟩
  intro k hk
  let arg : Iter g → Y := fun y => wrap y.1 y.2.1 (v y.1 y.2.1.val)
  let E := inputAt (fun x _ => w x) 1 k g z
  have input : Builds E (k+3) (fun y => w y.1) :=
    iter_access hk z (proj (i := 0) (by decide))
  have access : Builds E (k+3) (fun y => key (arg y)) :=
    input.pair ((iter_index k z).pair (iter_acc k z))
  apply (compose arg access bf).congr
  intro y
  unfold z
  conv => rhs; unfold v; dsimp only; rw [dite_eq_left y.2.1.isLt]

theorem mask {b : X → Bool} (h : Tests e n b) {f : X → Nat}
    (a : Builds (fun x : {x // b x = true} => e x.val) n (fun x => f x.val)) :
    Builds e n (fun x => if b x then f x else 0) := by
  let z (x : X) (j : Nat) := if j = 0 then 0 else f x
  have run : Builds e n (fun x => z x (b x).toNat) := by
    apply bounded z h (constant 0)
    intro k hk
    let p : Iter (fun x => (b x).toNat) → {x // b x = true} := fun y => ⟨y.1,by
      have := y.2.1.isLt
      cases g : b y.1 <;> simp [g] at *⟩
    apply (a.pull (d := inputAt e n k (fun x => (b x).toNat) z) p (by omega) ?_).congr
    · intro y; simp [z,p]
    · intro y i hi
      simp [p,inputAt,extend,put,hi,show i ≠ k by omega,show i ≠ k+2 by omega]
  exact run.congr (by intro x; cases t : b x <;> simp [z])

theorem Makes.cases {b : X → Bool} (h : Tests e n b) {R : X → Nat → Prop}
    (yes : Makes (fun x : {x // b x = true} => e x.val) n (fun x => R x.val))
    (no : Makes (fun x : {x // (!b x) = true} => e x.val) n (fun x => R x.val)) :
    Makes e n R := by
  obtain ⟨a,ba,ha⟩ := yes
  obtain ⟨c,bc,hc⟩ := no
  let f x := if i : b x = true then a ⟨x,i⟩ else 0
  let g x := if i : (!b x) = true then c ⟨x,i⟩ else 0
  have A := mask h (f := f) (ba.congr fun x => by simp [f,x.property])
  have B := mask h.neg (f := g) (bc.congr fun x => by simp only [g,x.property,dite_true])
  refine ⟨_,A.add B,fun x => ?_⟩
  cases t : b x with
  | true => simpa [f,t] using ha ⟨x,t⟩
  | false => simpa [g,t] using hc ⟨x,by simp [t]⟩

theorem dispatch {I : Type} (ls : Index.Listing I) (tag : X → I)
    (test : ∀ i, ∃ b, Tests e n b ∧ ∀ x, b x = true ↔ tag x = i)
    {R : X → Nat → Prop}
    (each : ∀ i {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      (∀ y, tag (p y) = i) → Makes d m (fun y => R (p y))) : Makes e n R := by
  suffices ∀ (is : List I) {Y : Type 1} (p : Y → X), (∀ y, tag (p y) ∈ is) →
      Makes (e ∘ p) n (fun y => R (p y)) from this _ id (fun x => ls.covers (tag x))
  intro is
  induction is with
  | nil =>
    intro Y p mem
    exact ⟨_,constant 0,fun y => False.elim (List.not_mem_nil (mem y))⟩
  | cons i is ih =>
    intro Y p mem
    obtain ⟨b,h,g⟩ := test i
    apply Makes.cases (restrict p h)
    · exact each i (p ∘ Subtype.val) (restrict _) (fun y => (g _).mp y.property)
    · apply ih (p ∘ Subtype.val)
      intro y
      exact (List.mem_cons.mp (mem y.val)).resolve_left fun eq =>
        by have := y.property; simp [(g _).mpr eq] at this

end Cost.Computation
