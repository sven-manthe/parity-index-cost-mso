import Index.Block
import Index.Contacts

/-! Move from the factor test on actual plays to the hypotheses of the
list procedures. No starting condition is imposed on a recursive tail. -/
namespace Index.Round

variable {K d h u v : Nat} {raw : Nat → Nat} {f : Nat → Action} {hit : Nat → Prop}

theorem finite_weaken {a : Nat} (hv : u ≤ v) (fin : ∃ B, Ceiling K v d a B) :
    ∃ B, Ceiling K u d a B := by
  obtain ⟨_,hg,hle,_⟩ := fin
  exact ceiling_exists (hg.weaken hv) hle

theorem StreamSafe.no_overflow (s : StreamSafe d h f hit)
    (room : v+h+v < K) (start : Routes K v d 0 (raw 0))
    (ok : ∀ i, innerAt K v d f raw i) (i : Nat) :
    (∃ B, Ceiling K v d (raw i) B) ∧ candidate K f raw i < K^d := by
  have r : Inner K v 0 d (raw 0) (window f 0 i) (raw i) :=
    inner_window (Nat.zero_le _) (fun t _ => s.fits t)
      (fun t _ _ => by simpa [innerAt] using ok t)
  have last : Inner K v 0 d (raw 0) (window f 0 (i+1)) (candidate K f raw i) := by
    rw [window_snoc (Nat.zero_le _)]
    exact .step _ r (s.fits i).1 (s.fits i).2 .refl
  have init : Routes K v (0+d) 0 (raw 0) := by simpa using start
  exact ⟨by simpa using routed_finite init r (s.safe i) room,
    routed_safe init last (s.safe _) room⟩

theorem StreamSafe.tail (s : StreamSafe d h f hit) (n : Nat) :
    StreamSafe d h (fun i => f (n+i)) (fun i => hit (n+i)) := by
  refine ⟨fun _ => s.fits _, fun _ => s.blank _, fun j => ?_⟩
  have eq : window (fun i => f (n+i)) 0 j = window f n (n+j) := by
    induction j with
    | zero => simp [window]
    | succ j ih =>
      rw [window_snoc (Nat.zero_le _), Nat.add_succ,window_snoc (Nat.le_add_right _ _),ih]
  rw [eq]
  exact s.part (Nat.le_refl _) (by omega)
end Index.Round

namespace Index.Block
open Factor
variable {G : Game} (t : Tree G) (π : Nat → Step G)

def past (n : Nat) := (List.range n).map π

def pending (n : Nat) := carry (source t) topHit 0 (past π n)

def atHit (i : Nat) := topHit (π i) = true

def stream (i : Nat) :=
  action (if topHit (π i) then some (max (pending t π i) (source t (π i))) else none)

theorem pending_succ (n : Nat) :
    pending t π (n+1) = next (source t) topHit (pending t π n) (π n) := by
  simp [pending,past,carry,List.range_succ,List.foldl_append]

theorem pending_lt (n : Nat) : pending t π n < G.colors := by
  induction n with
  | zero =>
    have : source t (π 0) < G.colors := (G.source _ _ _).isLt
    change 0 < G.colors
    omega
  | succ n ih =>
    have : source t (π n) < G.colors := (G.source _ _ _).isLt
    rw [pending_succ,next]
    split <;> omega

theorem stream_prefix (n : Nat) :
    Round.window (stream t π) 0 n = actions t (past π n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Round.window_snoc (Nat.zero_le _),ih]
    have eq : past π (n+1) = past π n ++ [π n] := by simp [past,List.range_succ]
    rw [eq]
    unfold actions
    rw [emit_append,List.map_append]
    rfl

theorem fits_stream {d : Nat} (digits : G.colors / 2 ≤ d)
    (i : Nat) : Round.Fits d (stream t π i) := by
  have := pending_lt t π i
  have : source t (π i) < G.colors := (G.source _ _ _).isLt
  unfold stream Round.Fits
  split <;> simp [action] <;> omega

/-- Only use safety up through step i and the routing comparisons strictly
before it. No continuation of the play or route at a flag is required.
The stream can be filled arbitrarily after i. -/
theorem first_flag {h d K v i : Nat} {raw : Nat → Nat}
    (digits : G.colors / 2 ≤ d) (even : (G.lo + G.width) % 2 = 0)
    (safe : Factor.Safe t h (past π (i+1))) (room : v+h+v < K)
    (start : Round.Routes K v d 0 (raw 0))
    (ok : ∀ j < i, Round.innerAt K v d (stream t π) raw j) :
    Round.candidate K (stream t π) raw i < K^d := by
  have r : Round.Inner K v 0 d (raw 0) (Round.window (stream t π) 0 i) (raw i) :=
    Round.inner_window (Nat.zero_le _) (fun j _ => fits_stream t π digits j)
      (fun j _ hj => by simpa [Round.innerAt] using ok j hj)
  have last : Round.Inner K v 0 d (raw 0) (Round.window (stream t π) 0 (i+1))
      (Round.candidate K (stream t π) raw i) := by
    rw [Round.window_snoc (Nat.zero_le _)]
    have fit := fits_stream t π digits i
    exact .step _ r fit.1 fit.2 .refl
  rw [stream_prefix] at last
  exact Round.routed_safe (by simpa using start) last (actions_safe even safe d) room

theorem stream_safe {h d : Nat} (digits : G.colors / 2 ≤ d)
    (even : (G.lo + G.width) % 2 = 0)
    (safe : ∀ n, Factor.Safe t h ((List.range n).map π)) :
    Round.StreamSafe d h (stream t π) (atHit π) := by
  constructor
  · exact fits_stream t π digits
  · intro i hi
    simp [stream,ite_eq_right (show ¬ topHit (π i) = true from hi),action]
  · intro i
    rw [stream_prefix]
    exact actions_safe even (safe i) d
end Index.Block
