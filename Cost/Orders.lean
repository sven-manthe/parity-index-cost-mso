import Cost.Counter

namespace Cost.Counter
open Index
variable {C : Type} {l v : List C} {x : C}

def factorial : Nat → Nat
  | 0 => 1
  | d+1 => factorial d * (d+1)

def insertions (x : C) : List C → List (List C)
  | [] => [[x]]
  | y::l => (x::y::l)::(insertions x l).map (List.cons y)

theorem ins_length (x : C) (l : List C) : (insertions x l).length = l.length+1 := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [insertions,ih]

theorem ins_sound (h : v ∈ insertions x l) : v.Perm (x::l) := by
  induction l generalizing v with
  | nil => simp [insertions] at h; rw [h]
  | cons y l ih =>
    rw [insertions,List.mem_cons] at h
    rcases h with rfl|h
    · exact .refl _
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact ((ih hw).cons y).trans (.swap x y l)

theorem ins_all (x : C) (a b : List C) : a ++ x::b ∈ insertions x (a++b) := by
  induction a with
  | nil =>
    cases b <;> simp [insertions]
  | cons y a ih =>
    rw [List.cons_append,List.cons_append,insertions]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def perms : List C → List (List C)
  | [] => [[]]
  | x::l => (perms l).flatMap (insertions x)

theorem perms_iff : v ∈ perms l ↔ v.Perm l := by
  induction l generalizing v with
  | nil => simp [perms]
  | cons y l ih =>
    rw [perms,List.mem_flatMap]
    constructor
    · rintro ⟨w,hw,insertion⟩
      exact (ins_sound insertion).trans (((ih).mp hw).cons _)
    · intro p
      obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (p.mem_iff.mpr List.mem_cons_self)
      exact ⟨a++b,ih.mpr (List.perm_middle.symm.trans p).cons_inv,ins_all y a b⟩

theorem perms_length (l : List C) : (perms l).length = factorial l.length := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have eq : ((perms l).map (fun w => (insertions y w).length)) =
        List.replicate (perms l).length (l.length+1) :=
      List.map_eq_replicate_iff.mpr (fun w h => (ins_length y w).trans
        (congrArg Nat.succ (perms_iff.mp h).length_eq))
    rw [perms,List.length_flatMap,eq,List.sum_replicate_nat,ih,List.length_cons,factorial]

abbrev Order (l : List C) := {w : List C // w.Perm l}
def init (l : List C) : Order l := ⟨l,.refl _⟩
def next (ord : Order l) (op : Ops C) : Order l :=
  ⟨shuffle op ord.val,(perm op ord.val).trans ord.property⟩

def orders (l : List C) : Listing (Order l) :=
  ⟨(perms l).attach.map (fun w => ⟨w.val,perms_iff.mp w.property⟩),by
    intro w
    exact List.mem_map.mpr ⟨⟨w.val,perms_iff.mpr w.property⟩,List.mem_attach ..,rfl⟩⟩

theorem orders_length (l : List C) : (orders l).elems.length = factorial l.length := by
  simp [orders,perms_length]

end Cost.Counter
