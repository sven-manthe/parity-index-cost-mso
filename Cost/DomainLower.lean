import Cost.DomainRealize
import Cost.DomainLarge
import Cost.DomainIntervals

/-! The two negative return rows and the width obstruction. Use
the very same injective code in the index and generator arguments. -/
namespace Index.Domain.Lower.Split
open Factor Encoding Challenge
open Cost.Prefix (regular_basis)
open Cost.Prefix.Deactivate (Generator)
variable {l k : Nat} {P : Aut l} {q : P.Q} {mix : Bool} (C : Split P q)

theorem mixed (kept : retained P q) (varied : varies P q) (allow : Allowed C true) :
    ¬ Every P 0 2 := by
  obtain ⟨S⟩ := seeds varied
  let f (a : Fin 3) := 2 - a.val
  obtain ⟨M,Z,_,eq,inj,h⟩ := C.realize S kept allow f
    (by intro a b; unfold f; omega) (some 2) (by intro a; simp [f]; omega)
  intro every
  apply mixed_image (M := M) (stop := Z) eq inj
  apply every
  intro t a
  obtain ⟨s,e,b⟩ := (image_iff ..).mp a
  apply h.accept s t e
  intro δ _ live
  apply (Mixed.restrict b).2 δ
  intro i hit
  apply live i
  rw [Function.comp_apply,hit]; rfl

theorem all_bits (S : Seeds P q) (kept : retained P q) (allow : Allowed C false) (k) :
    ∃ (M : Map k l) (v : Addr), M.stop = none ∧ M.Injective ∧
      Realization C S false (fun a => a.val+1) M v := by
  obtain ⟨M,_,v,eq,inj,h⟩ := C.realize S kept allow (fun a : Fin k => a.val+1)
    (by intro a b; omega) none (by simp)
  exact ⟨M,v,eq,inj,h⟩

theorem double (kept : retained P q) (varied : varies P q) (allow : Allowed C false)
    (a w : Nat) : ¬ Every P a w := by
  obtain ⟨S⟩ := seeds varied
  obtain ⟨M,_,none,inj,h⟩ := C.all_bits S kept allow (a+w+1+1)
  intro every
  apply hierarchy_image (a := 0) none inj (by decide) (by omega)
  apply every.mono (by omega) (by omega)
  intro t ok
  obtain ⟨s,e,_⟩ := (image_iff ..).mp ok
  exact h.accept s t e (by intro δ bad; contradiction)

/-- A regular source has a regular image. Apply the regular basis
theorem to the image of its singleton and use functionality. -/
theorem regular_output {M : Map k l} {s : InputTree k}
    (pad : M.Padded s) (h : ∃ n, Generated s n) :
    ∃ t, M.Expands s t ∧ ∃ n, Generated t n := by
  obtain ⟨n,i,r,g,e⟩ := h
  let G : Generator k n := ⟨i,r,g⟩
  have eq : G.tree = s := funext e
  have spec (t) : (image M G.aut).accepts t ↔ M.Expands s t := by
    simp [image_iff,G.singleton,eq]
  obtain ⟨t,a⟩ := M.total pad
  obtain ⟨v,m,ok,reg⟩ := regular_basis _ ⟨t,(spec t).mpr a⟩
  exact ⟨v,(spec v).mp ok,m,reg⟩

theorem unbounded (kept : retained P q) (varied : varies P q) (allow : Allowed C false) :
    ¬ BoundedWidth P := by
  obtain ⟨S⟩ := seeds varied
  obtain ⟨M,v,no,_,h⟩ := C.all_bits S kept allow 2
  obtain ⟨u,diff⟩ : ∃ u, tree (C.tag S 1) u ≠ tree (C.tag S 2) u := by
    apply Classical.byContradiction
    intro absent
    have := C.tag_inj S 1 2 (funext (by simpa using absent))
    contradiction
  let read : Fin l → Fin 2 := fun c => if c = tree (C.tag S 1) u then 0 else 1
  apply large_width P v (C.route v).path (C.marker ++ u) read
  intro s reg
  obtain ⟨t,e,finite⟩ := regular_output (M := M) (by simp [Map.Padded,no]) reg
  have live (a) : Live ((fun i : Fin 2 => i.val+1) ∘ s) a := by
    induction a using Labeling.snocInd with
    | nil => exact .root
    | snoc a d ih => exact .next d ih (Nat.succ_ne_zero _)
  refine ⟨t,h.accept s t e (by intro δ bad; contradiction),finite,fun a => ?_⟩
  rw [← List.append_assoc]
  change read (below t ((C.route v).atNode a ++ C.marker) u) = _
  rw [h.read s t e a (live a)]
  have split : s a = 0 ∨ s a = 1 := by omega
  rcases split with g|g <;> simp [read,g,Ne.symm diff]

end Index.Domain.Lower.Split
