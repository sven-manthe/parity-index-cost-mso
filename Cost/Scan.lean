import Cost.Points
import Cost.PrefixFixed

namespace Cost.Reg
open Index Index.Factor
open Cost.Prefix
variable {Q L : Type} (ls : Listing Q) [DecidableEq Q] (q₀ : Q)
  (next : Q → L → Bool → Q)

def scan (t : Addr → L) := addressRun q₀ (fun u q d => next q (t u) d)

omit [DecidableEq Q] in
theorem scan_snoc (t : Addr → L) (u : Addr) (d : Bool) :
    scan q₀ next t (u++[d]) = next (scan q₀ next t u) (t u) d := addressRun_child ..

def track {P : (Addr → L × Q) → Prop} (p : Reg P) :
    Reg (fun t : Addr → L => P (fun u => (t u,scan q₀ next t u))) := by
  let r := top (fun x : L × Q => x.2 = q₀)
  let s := edge (fun (x : L × Q) d y => y.2 = next x.2 x.1 d)
  refine (ex ls (r.and (s.and p))).congr ?_
  intro t
  constructor
  · rintro ⟨x,h,g,ok⟩
    have eq : x = scan q₀ next t := by
      funext u
      induction u using Labeling.snocInd with
      | nil => exact h
      | snoc u d ih =>
        rw [scan_snoc,← ih]; exact g u d
    rwa [← eq]
  · intro ok
    exact ⟨_,rfl,scan_snoc q₀ next t,ok⟩

end Cost.Reg
