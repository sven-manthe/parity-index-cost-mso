import Cost.DomainImageFair

/-! Extract an accepted source tree from a legal, fair decorated output.
At a stop, choose an entire accepting run on the padded subtree and keep
its successive restrictions. Fresh independent choices below the stop
would not guarantee parity. -/
namespace Index.Domain.Encoding.Image
open Factor
open Factor.Odd (pref pref_add)
variable {l k : Nat} {M : Map k l} {A : Aut k}

inductive Vertex (M : Map k l) (A : Aut k)
  | done (z : Fin k) (S : Fixed l) (h : stop M z = some S)
      (σ : A.Assignment) (ok : (fromState A (σ [])).Accepting (fun _ => z) σ)
  | live (q : A.Q) (a : Fin k) (x : Bool → A.Q) (r : Bool → Piece l A.states)
      (h : stop M a = none) (leg : A.delta a q (x false) (x true))
      (ok : ∀ d, Valid M A (.call (x d)) (r d))

namespace Vertex

def state : Vertex M A → A.Q
  | .done _ _ _ σ _ => σ []
  | .live q .. => q

def letter : Vertex M A → Fin k
  | .done z .. => z
  | .live _ a .. => a

def piece : Vertex M A → Piece l A.states
  | .done _ S _ σ _ => changeRoot (.call (σ [])) (fixed S)
  | .live q a _ r .. => expand M q a r

theorem choose {p : Piece l A.states} {q : A.Q} (h : Valid M A (.call q) p) :
    ∃ v : Vertex M A, v.state = q ∧ v.piece = p := by
  rcases call_cases h with ⟨z,S,st,⟨σ,acc⟩,eq⟩ | ⟨a,x,r,st,leg,ok,eq⟩
  · have e := root_state A acc
    have acc' : (fromState A (σ [])).Accepting (fun _ => z) σ := by rw [e]; exact acc
    exact ⟨.done z S st σ acc',e,by change changeRoot (.call (σ [])) (fixed S) = p; rw [e]; exact eq.symm⟩
  · exact ⟨.live q a x r st leg ok,rfl,eq.symm⟩

noncomputable def move : Vertex M A → Bool → Vertex M A
  | .done z S h σ ok,d =>
    .done z S h (sub σ [d]) (subtree (fromState A (σ [])) ok [d])
  | .live _ _ _ _ _ _ ok,d => (choose (ok d)).choose

theorem local_step (v : Vertex M A) :
    A.delta v.letter v.state (v.move false).state (v.move true).state ∧
    v.piece = expand M v.state v.letter (fun d => (v.move d).piece) := by
  cases v with
  | done z S h σ ok =>
    refine ⟨ok.1.2 [],?_⟩
    simp [piece,state,letter,expand,h]
  | live q a x r h leg ok =>
    have e (d) := (choose (ok d)).choose_spec.1
    have g (d) := (choose (ok d)).choose_spec.2
    simp only [move,e,g]
    exact ⟨leg,rfl⟩

theorem padded (v : Vertex M A) {S : Fixed l} (h : stop M v.letter = some S) (d : Bool) :
    (v.move d).letter = v.letter := by
  cases v with
  | done => rfl
  | live _ _ _ _ st _ _ => simp [letter,st] at h

noncomputable def run (v : Vertex M A) (u : Addr) := u.foldl move v

theorem child (v : Vertex M A) (u : Addr) (d : Bool) :
    v.run (u++[d]) = (v.run u).move d := by simp [run,List.foldl_append]

theorem done_state (z : Fin k) (S : Fixed l) (h : stop M z = some S)
    (σ : A.Assignment) (ok : (fromState A (σ [])).Accepting (fun _ => z) σ) (u : Addr) :
    ((Vertex.done z S h σ ok).run u).state = σ u := by
  induction u generalizing σ with
  | nil => rfl
  | cons d u ih =>
    exact ih (sub σ [d]) (subtree (fromState A (σ [])) ok [d])

theorem after_stop (v : Vertex M A) (δ : Word.Ray) (i : Nat)
    (h : stop M (v.run (pref δ i)).letter ≠ none) :
    MaxEven (fun j => A.priority (v.run (pref δ j)).state) := by
  suffices tail : MaxEven (fun j => A.priority (v.run (pref δ (i+j))).state) by
    obtain ⟨e,par,often,N,bound⟩ := tail
    refine ⟨e,par,?_,i+N,?_⟩
    · intro n
      obtain ⟨j,hj,h⟩ := often n
      exact ⟨i+j,by omega,h⟩
    · intro j hj
      simpa only [Nat.add_sub_of_le (by omega : i ≤ j)] using bound (j-i) (by omega)
  have f (j : Nat) :
      v.run (pref δ (i+j)) = (v.run (pref δ i)).run (pref (fun j => δ (i+j)) j) := by
    rw [pref_add]; simp [run,List.foldl_append]
  simp only [f]
  cases eq : v.run (pref δ i) with
  | live _ _ _ _ st _ _ => simp [eq,letter,st] at h
  | done z S st σ ok =>
    simp only [done_state]
    exact ok.2 _

theorem align (v : Vertex M A) :
    Aligned M (fun u => (v.run u).letter) (fun u => (v.run u).state)
      (fun u => (v.run u).piece) := by
  intro u
  simp only [child]
  exact (v.run u).local_step.2

theorem pad (v : Vertex M A) : M.Padded (fun u => (v.run u).letter) := by
  intro z S st u d h
  dsimp only at h ⊢
  rw [child]
  exact ((v.run u).padded ((stop_iff ..).mpr (show M.stop = some ((v.run u).letter,S) by
    rw [h]; exact st)) d).trans h

theorem accepted (v : Vertex M A) (init : A.initial v.state) (fair : Fair A v.piece) :
    A.accepts (fun u => (v.run u).letter) := by
  refine ⟨fun u => (v.run u).state,⟨init,?_⟩,?_⟩
  · intro u
    simp only [child]
    exact (v.run u).local_step.1
  · intro δ
    by_cases h : Ongoing M (fun u => (v.run u).letter) δ
    · exact (fair_iff v.align).mp fair δ h
    · simp only [Ongoing,Classical.not_forall] at h
      obtain ⟨i,hi⟩ := h
      exact v.after_stop δ i hi

end Vertex
end Index.Domain.Encoding.Image
