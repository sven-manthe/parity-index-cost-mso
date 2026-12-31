import Cost.DomainEncoding
import Cost.DomainAssemble

/-! The relational definition used by both compilers describes
a total function on padded trees, even for letters with unequal
context depths and a common nonempty path to both holes. -/
namespace Index.Domain.Encoding
open Factor Lower
variable {l k : Nat}

private theorem layer_same {s t : InputTree l} (L : Layer l) {n}
    (h : Same n s t) : Same n (L.fill s) (L.fill t) := by
  unfold Layer.fill
  split <;> rintro (_|⟨_|_,u⟩) hu <;> first | rfl | exact h u (by simp at hu; omega)

private theorem fill_same {s t : InputTree l} (v : Stem l) {n}
    (h : Same n s t) : Same n (fill v s) (fill v t) := by
  induction v with
  | nil => exact h
  | cons L v ih => exact layer_same L ih

private theorem guard (M : Map k l) (a : Fin k) (s t : Bool → InputTree l)
    (n : Nat) (h : ∀ d, Same n (s d) (t d)) :
    Same (n+1) (M.out a s) (M.out a t) := by
  have g : Same (n+1) ((M.frame a).plug s) ((M.frame a).plug t) := by
    unfold Frame.plug
    apply fill_same
    rintro (_|⟨_|_,u⟩) hu
    · rfl
    · exact fill_same _ (h _) u (by simpa using hu)
    · exact fill_same _ (h _) u (by simpa using hu)
  unfold Map.out
  cases M.stop
  · exact g
  · simp only; split; exact Same.ident _ _; exact g

theorem Map.total (M : Map k l) {s} (h : M.Padded s) : ∃ t, M.Expands s t := by
  let op (g : Addr → InputTree l) (a : Addr) := M.out (s a) (fun d => g (a++[d]))
  obtain ⟨g,e⟩ := fixed (op := op) (fun _ => (M.frame (s [])).label) (by
    intro n f g eq a
    exact guard M (s a) (fun d => f (a++[d])) (fun d => g (a++[d])) n (fun d => eq _))
  exact ⟨_,h,g,rfl,e⟩

theorem Map.unique (M : Map k l) {s t v} (h : M.Expands s t) (b : M.Expands s v) :
    t = v := by
  obtain ⟨_,f,rfl,hf⟩ := h
  obtain ⟨_,g,rfl,hg⟩ := b
  have same (n) (a) : Same n (f a) (g a) := by
    induction n generalizing a with
    | zero => intro u hu; omega
    | succ n ih =>
      rw [hf a,hg a]
      exact guard M _ _ _ n (fun _ => ih _)
  funext u
  exact fill_same _ (same (u.length+1) []) u (Nat.lt_succ_self _)

end Index.Domain.Encoding
