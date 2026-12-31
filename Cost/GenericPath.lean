import Cost.Logic
import Cost.GenericFO
import Cost.PrefixGeometry

/-! A path is certified by local transitions. In the finite cases
the single endpoint fixes all earlier addresses. In the infinite
case one closed set carries the chosen continuation. -/
namespace Cost.Generic
open Index Index.Factor
open Cost.Game

abbrev Strict (u v : Addr) := u <+: v ∧ u.length < v.length

variable {G : Game} (t : G.Tree) (T : G.Table)
  (state : Addr → Fin G.states) (move : Addr → G.Move)

abbrev source (u : Addr) : G.Pos := (u,state u)
abbrev reply (u : Addr) := T.reply (source state u) (move u)
abbrev target (u : Addr) := dest t (source state u) (move u) (reply T state move u)
abbrev next (u : Addr) := (target t T state move u).1

def LiveAt (u : Addr) :=
  legal t (source state u) (move u) ∧
  listed t (source state u) (move u) (reply T state move u) ∧
  state (next t T state move u) = (target t T state move u).2

def ClearAt (u : Addr) :=
  LiveAt t T state move u ∧ ¬ Marked t T (source state u) (move u)

def StopAt (u : Addr) :=
  legal t (source state u) (move u) ∧ ¬ ∃ r, listed t (source state u) (move u) r

def InitialPart (v : Addr) :=
  ∀ u, Strict u v → ClearAt t T state move u ∧ next t T state move u <+: v

def CountedAt (v x : Addr) :=
  ∃ u, u <+: v ∧ action t T (source state u) (move u) = .pay ∧
    x = next t T state move u ∧
    ∀ w, Strict u w → w <+: v → action t T (source state w) (move w) ≠ .reset

def Annotation (q : Fin G.states) (Z : Monadic) (active : Addr → Prop) :=
  state [] = q ∧
    ((∃ v, StopAt t state move v ∧ InitialPart t T state move v ∧ ∀ x, ¬ Z x) ∨
     (∃ v, InitialPart t T state move v ∧ LiveAt t T state move v ∧
       Marked t T (source state v) (move v) ∧ ∀ x, Z x ↔ CountedAt t T state move v x) ∨
     (∃ v, active [] ∧ (∀ u, active u → ClearAt t T state move u ∧
       active (next t T state move u) ∧ (¬ Strict u v → action t T (source state u) (move u) = .skip)) ∧
       ∀ x, ¬ Z x))

private theorem eq_of_prefixes {u v w : Addr} (hu : u <+: w) (hv : v <+: w)
    (len : u.length = v.length) : u = v :=
  (Prefix.Interval.prefix_order hu hv (Nat.le_of_eq len)).eq_of_length len

theorem annotation_sound {q : Fin G.states} {Z : Monadic} {active : Addr → Prop}
    (h : Annotation t T state move q Z active) : PathWitness t T ([],q) Z := by
  let a : Nat → Addr := Nat.rec [] (fun _ u => next t T state move u)
  have succ (i : Nat) : a (i+1) = next t T state move (a i) := rfl
  have len (i : Nat) : (a i).length = i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [succ]
      change ((a i) ++ [_]).length = i+1
      simp [ih]
  have pre (v : Addr) (hp : InitialPart t T state move v) :
      ∀ i ≤ v.length, a i <+: v := by
    intro i hi
    induction i with
    | zero => exact List.nil_prefix
    | succ i ih =>
      have g := ih (by omega)
      exact (hp (a i) ⟨g,by rw [len]; omega⟩).2
  have aligns (v : Addr) (hp : InitialPart t T state move v) (u : Addr) (hu : u <+: v) :
      a u.length = u := eq_of_prefixes (pre v hp u.length hu.length_le) hu (len _)
  have edge (i : Nat) (g : LiveAt t T state move (a i)) :
      legal t (source state (a i)) (move (a i)) ∧
      listed t (source state (a i)) (move (a i)) (reply T state move (a i)) ∧
      source state (a (i+1)) = target t T state move (a i) := by
    refine ⟨g.1,g.2.1,?_⟩
    exact Prod.ext rfl g.2.2
  have clean (i : Nat) (g : ClearAt t T state move (a i)) :
      (legal t (source state (a i)) (move (a i)) ∧
      listed t (source state (a i)) (move (a i)) (reply T state move (a i)) ∧
      source state (a (i+1)) = target t T state move (a i)) ∧
      ¬ Marked t T (source state (a i)) (move (a i)) :=
    ⟨edge i g.1,g.2⟩
  refine ⟨fun i => source state (a i),fun i => move (a i),Prod.ext rfl h.1,?_⟩
  rcases h.2 with ⟨v,stop,hp,_⟩|⟨v,hp,live,mark,count⟩|⟨v,root,branch,_⟩
  · left
    refine ⟨v.length,?_,fun i hi => clean i ((hp _ ⟨pre v hp i (Nat.le_of_lt hi),by rwa [len]⟩).1)⟩
    simpa only [aligns v hp v (List.prefix_refl _),StopAt] using stop
  · right; left
    have eq := aligns v hp v (List.prefix_refl _)
    refine ⟨v.length,fun i hi => clean i ((hp _ ⟨pre v hp i (Nat.le_of_lt hi),by rwa [len]⟩).1),
      edge _ (by simpa only [eq] using live),by simpa only [eq] using mark,?_⟩
    intro x
    rw [count]
    constructor
    · rintro ⟨u,uv,pay,rfl,notReset⟩
      have ueq := aligns v hp u uv
      refine ⟨u.length,by have := uv.length_le; omega,?_,?_,?_⟩
      · simpa only [ueq]
      · simp only [succ,ueq]
      · intro j low high
        apply notReset (a j)
        · exact ⟨by
            have p := pre v hp j (by omega)
            exact Prefix.Interval.prefix_order uv p (by rw [len]; omega),by rwa [len]⟩
        · exact pre v hp j (by omega)
    · rintro ⟨i,hi,pay,eqx,notReset⟩
      refine ⟨a i,pre v hp i (by omega),pay,eqx,?_⟩
      intro w uw wv
      have lo : i < w.length := by simpa only [len] using uw.2
      have upper := wv.length_le
      simpa only [aligns v hp w wv] using notReset w.length lo (by omega)
  · right; right
    have activeA (i : Nat) : active (a i) := by
      induction i with
      | zero => exact root
      | succ i ih => exact (branch _ ih).2.1
    exact ⟨fun i => clean i ((branch _ (activeA i)).1),v.length,
      fun i hi => (branch _ (activeA i)).2.2 (fun h => by have := h.2; rw [len] at this; omega)⟩


private def Route {G : Game} (t : G.Tree) (T : G.Table) (q : Nat → G.Pos) (a : Nat → G.Move) (i : Nat) :=
  legal t (q i) (a i) ∧ listed t (q i) (a i) (T.reply (q i) (a i)) ∧
    q (i+1) = dest t (q i) (a i) (T.reply (q i) (a i))

private theorem route_len {q : Nat → G.Pos} {a : Nat → G.Move} {n : Nat}
    (root : (q 0).1 = []) (path : ∀ i < n, Route t T q a i) :
    ∀ i ≤ n, (q i).1.length = i := by
  intro i hi
  induction i with
  | zero => rw [root]; rfl
  | succ i ih =>
    rw [(path i (by omega)).2.2]
    simp [dest,ih (by omega)]

private theorem route_prefix {q : Nat → G.Pos} {a : Nat → G.Move} {n : Nat}
    (path : ∀ i < n, Route t T q a i) (i j : Nat) (ij : i ≤ j) (jn : j ≤ n) :
    (q i).1 <+: (q j).1 := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact List.prefix_refl _
  | succ j ih =>
    by_cases same : i = j+1
    · exact same ▸ List.prefix_refl _
    · have h := ih (by omega) (by omega)
      have e : (q j).1 <+: (q (j+1)).1 := by
        rw [(path j (by omega)).2.2]
        exact List.prefix_append ..
      exact h.trans e

theorem annotation_complete {q : Fin G.states} {Z : Monadic}
    (h : PathWitness t T ([],q) Z) :
    ∃ (state : Addr → Fin G.states) (move : Addr → G.Move) (active : Addr → Prop) (Y : Monadic),
      Annotation t T state move q Y active ∧ ∀ u, Y u → Z u := by
  obtain ⟨p,a,start,h⟩ := h
  let state (u : Addr) := (p (List.length u)).2
  let move (u : Addr) := a (List.length u)
  have hand (i : Nat) (len : (p i).1.length = i) :
      source state (p i).1 = p i ∧ move (p i).1 = a i := by
    refine ⟨Prod.ext rfl ?_,?_⟩ <;> simp [state,move,len]
  have root : (p 0).1 = [] := congrArg Prod.fst start
  have initial : state [] = q := congrArg Prod.snd start
  have step (i : Nat) (len : (p i).1.length = i) (len' : (p (i+1)).1.length = i+1)
      (h : Route t T p a i) :
      next t T state move (p i).1 = (p (i+1)).1 ∧ LiveAt t T state move (p i).1 := by
    have ⟨s,m⟩ := hand i len
    have eq : next t T state move (p i).1 = (p (i+1)).1 := by
      unfold next target reply
      rw [s,m,h.2.2]
    refine ⟨eq,?_⟩
    unfold LiveAt
    refine ⟨by simpa only [s,m] using h.1,?_,?_⟩
    · unfold reply
      simpa only [s,m] using h.2.1
    · unfold target reply
      rw [eq,s,m,← h.2.2]
      simp [state,len']
  have initPart (n : Nat) (clear : ∀ i < n, Route t T p a i ∧
      ¬ Marked t T (p i) (a i)) :
      InitialPart t T state move (p n).1 := by
    let route i hi := (clear i hi).1
    have ln := route_len t T root route
    intro u hu
    have ui : u.length < n := by simpa only [ln n (Nat.le_refl _)] using hu.2
    have he : (p u.length).1 = u := eq_of_prefixes
      (route_prefix t T route _ _ (Nat.le_of_lt ui) (Nat.le_refl _)) hu.1 (ln _ (Nat.le_of_lt ui))
    have z := clear u.length ui
    have live := step u.length (ln _ (Nat.le_of_lt ui)) (ln _ (by omega)) z.1
    have handU := hand u.length (ln _ (Nat.le_of_lt ui))
    rw [he] at live handU
    exact ⟨⟨live.2,by simpa only [handU.1,handU.2] using z.2⟩,live.1.symm ▸
      route_prefix t T route _ _ (by omega) (Nat.le_refl _)⟩
  rcases h with ⟨n,stop,clear⟩|⟨n,clear,last,mark,count⟩|⟨clear,n,quiet⟩
  · refine ⟨state,move,fun _ => False,fun _ => False,
      ⟨initial,.inl ⟨(p n).1,?_,initPart n clear,by simp⟩⟩,by simp⟩
    have ln := route_len t T root (fun i hi => (clear i hi).1) n (Nat.le_refl _)
    have ⟨ss,mm⟩ := hand n ln
    simpa only [StopAt,ss,mm] using stop
  · let route i (hi : i < n+1) : Route t T p a i := by
      by_cases eq : i = n
      · exact eq.symm ▸ last
      · exact (clear i (by omega)).1
    have ln := route_len t T root route
    have handAt i (hi : i ≤ n+1) := hand i (ln i hi)
    obtain ⟨sn,mn⟩ := handAt n (by omega)
    have l := step n (ln n (by omega)) (ln (n+1) (Nat.le_refl _)) last
    refine ⟨state,move,fun _ => False,Z,⟨initial,.inr (.inl
      ⟨(p n).1,initPart n clear,l.2,by simpa only [sn,mn] using mark,?_⟩)⟩,fun _ => id⟩
    intro x
    rw [count]
    constructor
    · rintro ⟨i,hi,pay,eq,rest⟩
      have ⟨si,mi⟩ := handAt i (by omega)
      have hx := (step i (ln i (by omega)) (ln (i+1) (by omega)) (route i hi)).1
      refine ⟨(p i).1,route_prefix t T route i n (by omega) (by omega),
        by simpa only [si,mi] using pay,eq.trans hx.symm,?_⟩
      intro u between uv
      have le : u.length ≤ n := by simpa only [ln n (by omega)] using uv.length_le
      have len := ln u.length (by omega)
      have eu : (p u.length).1 = u := eq_of_prefixes
        (route_prefix t T route _ _ le (by omega)) uv len
      have lt : i < u.length := by simpa only [ln i (by omega)] using between.2
      have h := rest _ lt (by omega)
      have hs := handAt u.length (by omega)
      rw [eu] at hs
      simpa only [hs.1,hs.2] using h
    · rintro ⟨u,uv,pay,eq,rest⟩
      have le : u.length ≤ n := by simpa only [ln n (by omega)] using uv.length_le
      have eu : (p u.length).1 = u := eq_of_prefixes
        (route_prefix t T route _ _ le (by omega)) uv (ln _ (by omega))
      have hs := handAt u.length (by omega)
      have ex := (step u.length (ln _ (by omega)) (ln (u.length+1) (by omega)) (route _ (by omega))).1
      rw [eu] at hs ex
      refine ⟨u.length,by omega,by simpa only [hs.1,hs.2] using pay,eq.trans ex,?_⟩
      intro j lo hi
      have stepPrefix := route_prefix t T route u.length j (by omega) (by omega)
      rw [eu] at stepPrefix
      have st := rest (p j).1 ⟨stepPrefix,by simpa only [ln j (by omega)]⟩
        (route_prefix t T route j n (by omega) (by omega))
      have g := handAt j (by omega)
      simpa only [g.1,g.2] using st
  · have ln (i : Nat) : (p i).1.length = i :=
      route_len t T root (n := i+1) (fun j _ => (clear j).1) i (by omega)
    let active (u : Addr) := ∃ i, (p i).1 = u
    refine ⟨state,move,active,fun _ => False,
      ⟨initial,.inr (.inr ⟨(p n).1,⟨0,root⟩,?_,by simp⟩)⟩,by simp⟩
    rintro u ⟨i,rfl⟩
    have g := step i (ln i) (ln _) (clear i).1
    have e := hand i (ln i)
    refine ⟨⟨g.2,by simpa only [e.1,e.2] using (clear i).2⟩,⟨i+1,g.1.symm⟩,?_⟩
    intro no
    have le : n ≤ i := by
      by_cases lt : i < n
      · exact (no ⟨route_prefix t T (n := n) (fun j _ => (clear j).1) i n (by omega)
          (Nat.le_refl _),by simpa only [ln]⟩).elim
      · omega
    simpa only [e.1,e.2] using quiet i le

end Cost.Generic
