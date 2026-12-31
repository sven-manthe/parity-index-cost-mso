import Cost.Expansion

namespace Cost.Row.Contract
open Index.Round

variable {α : Type} {G : Game} {t : G.Tree} {b : Nat} (P : Game.Plan t b)

abbrev atP (x : P.S) : G.Pos := (P.pos x).1
abbrev cost (x : P.S) := (P.pos x).2 / 2

theorem take {x : P.S} {o : Op} {q : G.Pos}
    (h : Fires t (atP P x) (P.play x) o q) :
    ∃ d, ¬ (Game.exits t b).stop (P.pos x) (P.play x) d ∧
      atP P (P.update x d) = q ∧ cost P (P.update x d) = o.act (cost P x) ∧
      (o = .reset → (P.pos (P.update x d)).2 % 2 = 1) := by
  obtain ⟨d,list,op,dest⟩ := h
  have act : ¬ (Game.exits t b).stop (P.pos x) (P.play x) d := fun nh => nh list
  refine ⟨d,act,?_⟩
  unfold atP cost at *
  rw [P.step x d act]
  change Game.dest t _ _ _ = q ∧ (_ : Nat) / 2 = _ ∧ _
  simp [Game.board,Game.advance,dest,op,Op.charge]
  intro eq
  rw [eq]
  simp [Op.pack]

theorem paid {p : G.Pos} {k} (bill : Finish t p k) (x : P.S) (atX : atP P x = p) :
    cost P x + k ≤ b := by
  induction bill generalizing x with
  | done => exact (P.legal x).1
  | skip edge _ ih =>
    subst_vars
    obtain ⟨d,_,next,z,_⟩ := take P (edge (P.play x)).1
    have := ih _ next
    rwa [z] at this
  | pay edge _ ih =>
    subst_vars
    obtain ⟨d,_,next,z,_⟩ := take P (edge (P.play x)).1
    have := ih _ next
    rw [z,Op.act] at this
    omega

theorem single {x : P.S} {o : Op} {q : G.Pos}
    (h : Fires t (atP P x) (P.play x) o q) :
    ∃ y, atP P y = q ∧ cost P y = o.act (cost P x) ∧ Game.Piece P x y (o = .reset) := by
  obtain ⟨d,act,next,z,m⟩ := take P h
  refine ⟨P.update x d,next,z,1,fun i => if i = 0 then x else P.update x d,
    fun _ => d,by decide,rfl,rfl,?_,fun eq => ⟨1,by decide,by decide,m eq⟩⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  exact ⟨act,rfl⟩

theorem snoc {x y : P.S} {m : Prop} (prev : Game.Piece P x y m)
    (d : G.Reply) (act : ¬ (Game.exits t b).stop (P.pos y) (P.play y) d) :
    Game.Piece P x (P.update y d) m := by
  obtain ⟨n,s,a,pos,init,stop,steps,mark⟩ := prev
  let v i := if i ≤ n then s i else P.update y d
  let r i := if i < n then a i else d
  refine ⟨n+1,v,r,by omega,by simpa [v] using init,by simp [v,Nat.not_succ_le_self],?_,?_⟩
  · intro i hi
    by_cases h : i < n
    · simpa [v,r,h,Nat.le_of_lt h,show i+1 ≤ n from h] using steps i h
    · have eq : i = n := by omega
      simp [v,r,eq,stop,act,Nat.not_succ_le_self]
  · intro hm
    obtain ⟨i,lo,hi,flag⟩ := mark hm
    exact ⟨i,lo,by omega,by simpa [v,hi] using flag⟩

theorem travel {F : G.Pos → Prop} {p : G.Pos} {x : P.S} {m : Prop}
    (h : Skips t F p) (y : P.S) (atY : atP P y = p) (prev : Game.Piece P x y m) :
    ∃ z, F (atP P z) ∧ cost P z = cost P y ∧ Game.Piece P x z m := by
  induction h generalizing y with
  | here ok => exact ⟨y,atY.symm ▸ ok,rfl,prev⟩
  | step edge _ ih =>
    subst_vars
    obtain ⟨d,act,next,z,_⟩ := take P (edge (P.play y)).1
    obtain ⟨w,ok,eq,piece⟩ := ih _ next (snoc P prev d act)
    exact ⟨w,ok,eq.trans z,piece⟩


variable {T : Tree α} {X : Deco} {p₀ : G.Pos}

theorem contract (E : Expansion t T X p₀) (win : Game.Wins t b p₀) :
    Nonempty (Plan T X b) := by
  obtain ⟨Q,start,eq⟩ := win
  let S := {u : Loc × Q.S // E.R u.1 (atP Q u.2)}
  have init (a : Bool) : ∃ s : S, s.val.1 = .row [] a ∧ cost Q s.val.2 = 0 := by
    obtain ⟨q,h,atQ⟩ := E.first (Q.play start) a
    have root : atP Q start = p₀ := congrArg Prod.fst eq
    rw [← root] at h
    obtain ⟨x,atX,z,_⟩ := single Q h
    refine ⟨⟨(.row [] a,x),by simpa only [atX] using atQ⟩,rfl,?_⟩
    change cost Q x = 0
    rw [z]
    simp [Op.act,cost,eq]
  obtain ⟨i,hi⟩ := Classical.axiomOfChoice init
  refine ⟨⟨S,fun s => s.val.1,fun s => cost Q s.val.2,fun s => E.read (Q.play s.val.2),
    i,fun a => (hi a).1,fun a => (hi a).2,fun s => (Q.legal s.val.2).1,?_,
    fun s o u => Game.Piece Q s.val.2 u.val.2 (o = .reset),?_,?_⟩⟩
  · rintro ⟨⟨l,x⟩,rel⟩ r a rfl sel
    rcases E.matchAt _ _ rel with ⟨k,bill,finish⟩ | ⟨no,_⟩
    · cases bill
      exact paid Q finish x rfl
    · exact False.elim (no _ (.length sel))
  · intro s o l step
    rcases E.matchAt _ _ s.property with ⟨k,bill,_⟩ | ⟨_,sim,_⟩
    · exact False.elim (bill.blocks step)
    obtain ⟨q,h,path⟩ := sim _ _ _ step
    obtain ⟨x,pos,z,piece⟩ := single Q h
    obtain ⟨y,atY,eq,c⟩ := travel Q path x pos piece
    exact ⟨⟨(l,y),atY⟩,rfl,eq.trans z,c⟩
  · intro s o links
    apply not_often
    intro often
    exact Game.no_chain Q often (fun j => (s j).val.2) links

end Cost.Row.Contract
