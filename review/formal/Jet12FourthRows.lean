import Jet12Fits

/-! The split fourth-power case at 2 uses only m/2−1 for m≥5.
Since the exact derivative loss is at most two, this deliberately
lowered row works for both parities. At m=4 parity is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.Project12
open Jet Local12.Plan PQ

variable {q m : ℕ}
theorem Fits.four (l : Bool) : Fits 2 4 l Fourth.first (delta six) 0 := by
  cases l <;> norm_num [Fits,C,D,wt,line,delta,Fourth.first,depth,rootCost]

theorem Fits.reduced (hm : 5≤m) (l : Bool) :
    Fits 2 m l Fourth.base (delta six) ((m:ℝ)-5) := by
  have ht : 5≤(m:ℝ) := by exact_mod_cast hm
  have hk := (rootCost_bounds 2 m).2
  cases l <;> norm_num [Fits,C,D,wt,line,delta,Fourth.base,depth] <;>
    (repeat' apply And.intro) <;> linarith

theorem Fits.fourth_three (hm : 7≤m) (l : Bool) :
    Fits 3 m l Fourth.ram (delta six) ((m:ℝ)-7) := by
  have ht : 7≤(m:ℝ) := by exact_mod_cast hm
  cases l <;> norm_num [Fits,C,D,wt,line,delta,Fourth.ram,depth,rootCost] <;>
    (repeat' apply And.intro) <;> linarith

theorem Fits.fourth_good (h₂ : q≠2) (h₃ : q≠3) (hm : 7≤m) (l : Bool) :
    Fits q m l Fourth.other (delta six) ((m:ℝ)-7) := by
  have ht : 7≤(m:ℝ) := by exact_mod_cast hm
  cases l <;> norm_num [Fits,C,D,wt,line,delta,Fourth.other,depth,rootCost,h₂,h₃] <;>
    (repeat' apply And.intro) <;> linarith

def fourthMenu (n m : ℕ) (l : Bool) (u : ℝ) : Prop :=
  let t := (m:ℝ)-Quartic.depth n
  u=wt Fourth.first (delta six) 0 l ∨
  u=wt Fourth.base (delta six) ((m:ℝ)-5) l ∨
  u=wt (ram six) (delta six) t l ∨
  u=wt (init six) (delta six) t l ∨
  u=wt Fourth.ram (delta six) t l ∨
  u=wt Fourth.other (delta six) t l

end FC.Fibre.Project12
#print axioms FC.Fibre.Project12.Fits.reduced
#print axioms FC.Fibre.Project12.Fits.fourth_three
#print axioms FC.Fibre.Project12.Fits.fourth_good
