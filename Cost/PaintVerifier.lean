import Cost.PaintScan

namespace Cost.Prefix
open Index Index.Factor
variable {l m r : Nat} {A : Aut m} {view : Fin m → Fin l} {lift : Fin l → Fin m}
  {hit : Fin r → Fin m → Prop}

theorem exact_at {p : Addr → Paint (l := l) A hit} (e : Exact A view lift hit p)
    (u : Addr) (i : Fin r) (c : Fin (colors A hit)) (q : A.Q) :
    (p u).1.2.1 ((eventTypes A hit).code (i,c,q)) = true ↔
      (profileReturns A view (lift ∘ fun a => (p a).1.1) hit).event c q (hit i) u := by
  simpa only [Listing.read_code] using e u ((eventTypes A hit).code (i,c,q))

def follows (x : Paint (l := l) A hit) :=
  ∀ (i : Fin r) (c : Fin (colors A hit)) (q : A.Q),
    x.1.2.2 ((eventTypes A hit).code (i,c,q)) = true →
    x.1.2.1 ((eventTypes A hit).code (i,c,q)) = true

theorem follows_iff {p : Addr → Paint (l := l) A hit} (e : Exact A view lift hit p) :
    (∀ u, follows (p u)) ↔ ValidMarks A view lift hit p :=
  ⟨fun h i c q u mark => (exact_at e u i c q).mp (h u i c q mark),
   fun h u i c q mark => (exact_at e u i c q).mpr (h i c q u mark)⟩

namespace WitnessTest
variable [∀ i, DecidablePred (hit i)] (W : WitnessTest A view lift hit)

def verify : Reg (fun p => Painted A view lift hit p ∧ Exact A view lift hit p ∧
    ValidMarks A view lift hit p ∧ ¬ Wanted A view lift hit p) := by
  letI : DecidablePred (@follows l m r A hit) := fun x => by unfold follows; infer_instance
  let check := (Coloring.monitor A view lift hit).and
    ((Reg.all (@follows l m r A hit)).and W.test.neg)
  refine check.congr ?_
  intro p
  constructor
  · rintro ⟨⟨paint,events⟩,ok,no⟩
    have valid := (follows_iff events).mp ok
    exact ⟨paint,events,valid,fun w => no ((W.correct p paint events valid).mpr w)⟩
  · rintro ⟨paint,events,valid,no⟩
    exact ⟨⟨paint,events⟩,(follows_iff events).mpr valid,fun w => no ((W.correct p paint events valid).mp w)⟩

def predicate (x : Addr → MarkLetter l (eventTypes A hit).elems.length) :=
  let t := fun u => (x u).1
  let marks := labelsToMark A hit (fun u => (x u).2.2)
  let R := profileReturns A view (lift ∘ t) hit
  eventsFor A view lift hit t (fun u => (x u).2.1) ∧
  (∀ i c q u, marks i c q u → R.event c q (hit i) u) ∧ ¬ HasWitness R hit marks

include W in
def decide : Reg (@predicate l m r A view lift hit) := by
  refine (Reg.ex (Listing.fin _).option (verify W)).congr ?_
  intro x
  exact ⟨fun ⟨_,_,h⟩ => h,fun h =>
    ⟨(profileReturns A view (lift ∘ fun u => (x u).1) hit).color,fun _ => rfl,h⟩⟩

include W in
def verifier : ClauseVerifier A view lift hit where
  ordinary := (decide W).code (markAlphabet l (eventTypes A hit).elems.length).read
  correct t events marks := by
    rw [(decide W).iff]
    unfold markInput
    simp only [Listing.read_code]
    rfl

end WitnessTest
end Cost.Prefix
