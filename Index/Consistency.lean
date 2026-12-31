import Index.Factor

/-! Consistency check for the two one-sided semantics. No determinacy is needed. -/
namespace Index.Factor
variable {G : Game} {t : Tree G} {x₀ : Pos G} {h m : Nat}
  {T : Table G m} {i₀ : Fin m}

private theorem path {α β : Type} (w : α → List β) (x : α) (init : w x = [])
    (step : ∀ a, ∃ b z, w b = w a ++ [z]) :
    ∃ π : Nat → β, ∀ n, ∃ y, w y = (List.range n).map π := by
  let f (a : α) := Classical.choose (step a)
  let g (a : α) := Classical.choose (Classical.choose_spec (step a))
  have rule (a : α) : w (f a) = w a ++ [g a] :=
    Classical.choose_spec (Classical.choose_spec (step a))
  let p := Nat.rec (motive := fun _ => α) x (fun _ a => f a)
  let π := fun n => g (p n)
  refine ⟨π, fun n => ⟨p n, ?_⟩⟩
  induction n with
  | zero => exact init
  | succ n ih =>
    change w (f (p n)) = _
    rw [rule,ih,List.range_succ,List.map_append]
    rfl

/-- Playing a legal spoiling table against a purported winning strategy
constructs an infinite compatible play. No terminal is possible. -/
theorem incompatible (legal : Legal t T) (bad : Spoils t T i₀ x₀ h) :
    ¬ EveWins t x₀ h := by
  rintro ⟨σ,good,par⟩
  obtain ⟨noEnd,reject⟩ := bad
  let E := Reach t (fun w x a => σ w x = some a)
    (fun _ _ _ _ _ => True) x₀ ()
  let A := Reach t (fun _ _ _ => True)
    (fun x i a r j => T x i a = some (r,j)) x₀ i₀
  let Both := { d : History G × Pos G × Fin m // E d.1 d.2.1 () ∧ A d.1 d.2.1 d.2.2 }
  let history (d : Both) := d.val.1
  let origin : Both := ⟨([],x₀,i₀),.start,.start⟩
  have step (d : Both) : ∃ b z, history b = history d ++ [z] := by
    obtain ⟨⟨w,x,i⟩,he,ha⟩ := d
    obtain ⟨hs,a,hen,hσ⟩ := good w x () he
    obtain ⟨r,j,hr,ht⟩ := legal x i a hen (noEnd w x i ha hs a hen)
    exact ⟨⟨(w ++ [(x,a,r)], nextPos t x a r,j),
      .extend he hen hσ hr trivial,.extend ha hen trivial hr ht⟩,(x,a,r),rfl⟩
  obtain ⟨π,hπ⟩ := path history origin rfl step
  apply reject π
  · intro n
    obtain ⟨d,hd⟩ := hπ n
    rw [← hd]
    exact ⟨_,_,d.property.2⟩
  · intro n
    obtain ⟨d,hd⟩ := hπ n
    rw [← hd]
    exact (good _ _ _ d.property.1).1
  · apply par π
    intro n
    obtain ⟨d,hd⟩ := hπ n
    rw [← hd]
    exact ⟨_,_,d.property.1⟩
end Index.Factor
