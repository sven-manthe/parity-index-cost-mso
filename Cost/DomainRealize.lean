import Cost.DomainFrames

namespace Index.Domain.Lower.Split
open Factor Encoding Challenge
variable {l k : Nat} {P : Aut l} {q : P.Q} {mix : Bool} (C : Split P q) (S : Seeds P q)

structure Realization (C : Split P q) (S : Seeds P q) (mix : Bool)
    (f : Fin k → Nat) (M : Map k l) (v : Addr) : Prop where
  read : ∀ s t, M.Expands s t → ∀ u, Live (f ∘ s) u →
    below t ((C.route v).atNode u ++ C.marker) = tree (C.tag S (f (s u)))
  accept : ∀ s t, M.Expands s t → Admissible mix (f ∘ s) → P.accepts t

theorem realize (kept : retained P q) (allow : Allowed C mix) (f : Fin k → Nat)
    (inj : ∀ a b, f a = f b → a = b) (z : Option (Fin k)) (stop : ∀ a, f a = 0 ↔ z = some a) :
    ∃ (M : Map k l) (Z : Fixed l) (v : Addr), M.stop = z.map (fun x => (x,Z)) ∧
      M.Injective ∧ Realization C S mix f M v := by
  obtain ⟨c,hc⟩ := access P kept
  obtain ⟨M,Z,ez,hM⟩ := C.frameMap S c f z stop
  have padding {s t} (e : M.Expands s t) : Padded z s :=
    fun a ha => e.1 a Z (by simp [ez,ha])
  have identify {s t} (e : M.Expands s t) (E : Code C (f ∘ s) (C.tag S)) :
      t = c.fill (tree (E.g [])) := M.unique e (hM s E (padding e))
  have read (s t) (e : M.Expands s t) (u) (live : Live (f ∘ s) u) :
      below t ((C.route c.address).atNode u ++ C.marker) = tree (C.tag S (f (s u))) := by
    obtain ⟨E⟩ := C.assemble (f ∘ s) (C.tag_done S)
    have acc (T : InputTree l) : below (c.fill T) c.address = T := funext (c.recover T)
    rw [identify e E,C.shift,List.append_assoc,below_append,acc,tree_below,E.display live]
    rfl
  refine ⟨M,Z,c.address,ez,?_,read,?_⟩
  · intro s r t a b
    have same (u) (x : Live (f ∘ s) u) (y : Live (f ∘ r) u) : s u = r u :=
      inj _ _ (C.tag_inj S _ _ ((read _ _ a u x).symm.trans (read _ _ b u y)))
    have all (u) : s u = r u ∧ (Live (f ∘ s) u ∧ Live (f ∘ r) u ∨ z = some (s u)) := by
      induction u using Labeling.snocInd with
      | nil => exact ⟨same _ .root .root,.inl ⟨.root,.root⟩⟩
      | snoc u d ih =>
        by_cases hit : z = some (s u)
        · have e := padding a _ hit u d rfl
          have g := padding b _ hit u d ih.1.symm
          exact ⟨e.trans g.symm,.inr (by rwa [e])⟩
        obtain ⟨x,y⟩ := ih.2.resolve_right hit
        have nz := mt (stop _).mp hit
        have p := Live.next d x nz
        have k := Live.next d y (by simpa only [Function.comp_apply,← ih.1] using nz)
        exact ⟨same _ p k,.inl ⟨p,k⟩⟩
    exact funext fun u => (all u).1
  · intro s t e adm
    obtain ⟨E⟩ := C.assemble (f ∘ s) (C.tag_done S)
    obtain ⟨r,h,_⟩ := hc _ _ (done_iff.mp (E.done allow adm))
    rw [identify e E]
    exact ⟨r,h⟩

end Index.Domain.Lower.Split
