import Cost.PrefixFixed
import Cost.Sites

/-! A counter at an address counts increment *targets* on its ancestral
path. An incoming reset deletes all earlier sites, including when the reset
itself is a check. The value read by a check is taken at its source. -/
namespace Cost.Reverse
open Index Index.Factor
open Cost.Prefix (addressRun addressRun_child)

variable {A : Type}

def incoming (z : A) (f : Addr → Bool → A) : Addr → A :=
  addressRun z (fun x _ d => f x d)

@[simp] theorem incoming_child (z : A) (f : Addr → Bool → A) (x : Addr) (d : Bool) :
    incoming z f (x++[d]) = f x d := addressRun_child ..

def resets (o : SOp) := o = .clear ∨ o = .checkReset

variable (f : Addr → Bool → SOp)

def Site (x y : Addr) :=
  x <+: y ∧ incoming .hold f x = .increment ∧
  ∀ z, (x <+: z ∧ x.length < z.length) → z <+: y → ¬ resets (incoming .hold f z)

private theorem before_child {x y : Addr} {d : Bool} (h : x <+: y++[d])
    (ne : x ≠ y++[d]) : x <+: y := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append y [d]) with h'|h'
  · exact h'
  · have le := h.length_le
    simp only [List.length_append,List.length_singleton] at le
    have lt : x.length < y.length + 1 := Nat.lt_of_le_of_ne le (fun e =>
      ne (h.eq_of_length (by simpa using e)))
    exact (h'.eq_of_length_le (by omega)) ▸ List.prefix_refl _

private theorem site_child (x y : Addr) (d : Bool) :
    Site f x (y++[d]) ↔
      (x = y++[d] ∧ f y d = .increment) ∨ (Site f x y ∧ ¬ resets (f y d)) := by
  have pre := List.prefix_append y [d]
  constructor
  · rintro ⟨le,inc,ok⟩
    by_cases e : x = y++[d]
    · exact .inl ⟨e,by simpa [e] using inc⟩
    have p := before_child le e
    have lt : x.length < (y++[d]).length := by simpa using Nat.lt_succ_of_le p.length_le
    exact .inr ⟨⟨p,inc,fun z a b => ok z a (b.trans pre)⟩,
      by simpa using ok _ ⟨le,lt⟩ (List.prefix_refl _)⟩
  · rintro (⟨rfl,inc⟩|⟨⟨le,inc,ok⟩,nr⟩)
    · refine ⟨List.prefix_refl _,by simpa,?_⟩
      exact fun _ a b => False.elim (Nat.not_le_of_lt a.2 b.length_le)
    · refine ⟨le.trans pre,inc,fun z low high => ?_⟩
      by_cases e : z = y++[d]
      · simpa [e]
      exact ok z low (before_child high e)

def sites : Addr → List Addr :=
  addressRun [] fun y l d => match f y d with
    | .hold => l
    | .increment => (y++[d])::l
    | .clear | .checkReset => []

def value (x : Addr) := (sites f x).length

theorem value_child (y : Addr) (d : Bool) :
    value f (y++[d]) = Sharp.advance (f y d) (value f y) := by
  unfold value sites
  rw [addressRun_child]
  cases f y d <;> rfl

theorem mem_sites (x y : Addr) : x ∈ sites f y ↔ Site f x y := by
  induction y using Labeling.snocInd with
  | nil =>
    have no : ¬ Site f x [] := by
      rintro ⟨pre,inc,_⟩
      have eq := pre.eq_of_length_le (Nat.zero_le _)
      subst x
      contradiction
    exact iff_of_false (List.not_mem_nil (a := x)) no
  | snoc y d ih =>
    rw [site_child,← ih]
    unfold sites
    rw [addressRun_child]
    cases f y d <;> simp [resets]

theorem distinct (y : Addr) : (sites f y).Nodup := by
  induction y using Labeling.snocInd with
  | nil => exact List.nodup_nil
  | snoc y d ih =>
    have ne : y++[d] ∉ sites f y := by
      intro h
      have absurd := ((mem_sites f _ _).mp h).1.length_le
      simp only [List.length_append,List.length_singleton] at absurd
      omega
    unfold sites at *
    rw [addressRun_child]
    cases f y d <;> simp [ne,ih]

theorem counted {U : Addr → Bool} {y : Addr} {b : Nat}
    (h : ∀ x, U x = true ↔ Site f x y) :
    AtMost (fun x => U x = true) b ↔ value f y ≤ b := by
  constructor
  · rintro ⟨l,len,cover⟩
    exact Nat.le_trans ((distinct f y).length_le_of_subset (l₂ := l)
      (fun x hx => cover x ((h x).mpr ((mem_sites f x y).mp hx)))) len
  · exact fun le => ⟨_,le,fun x hx => (mem_sites f x y).mpr ((h x).mp hx)⟩

theorem value_ray (δ : Word.Ray) (i : Nat) :
    value f (Odd.pref δ i) = sCount (fun j => f (Odd.pref δ j) (δ j)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Odd.pref_succ,value_child,ih,sCount]
    cases f (Odd.pref δ i) (δ i) <;> rfl

end Cost.Reverse
