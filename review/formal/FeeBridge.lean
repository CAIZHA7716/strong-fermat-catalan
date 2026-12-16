import FeeBridgeAssembly
import ZeroGainBase
import Local6

/-! Exact positive-frequency comparison costs for all six profiles.
The input is the same rational partition used for the local gains.
No local comparison inequality is asserted in this file. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.FeeBridge
open Real MeasureTheory Set Fees

def toSeg (I : Gain.Segment) : Interval :=
  ((I.2.1:ℝ)⁻¹,(I.1:ℝ)⁻¹,if I.2.2 then 2 else 1)

def rev (P : Gain.Profile) := (P.map toSeg).reverse
def cost (P : Gain.Profile) := exactCost (rev P)

theorem oneAt_eq (I : Gain.Segment) (z : ℝ) :
    oneAt (toSeg I) z =
    ((if (I.1:ℝ)≤z ∧ z<(I.2.1:ℝ) then (if I.2.2 then 2 else 1) else 0 : ℕ):ℝ) := by
  simp only [oneAt,indicator,window,toSeg,inv_inv,mem_Ico]
  split <;> simp

theorem order_eq (P : Gain.Profile) (z : ℝ) :
    orderAt (rev P) z = (Zero.orderAt P z:ℝ) := by
  simp only [orderAt,rev,List.map_reverse,List.sum_reverse,List.map_map,
    Function.comp_def,Zero.orderAt,oneAt_eq]
  induction P with
  | nil => simp
  | cons I P ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.cast_add,ih]

theorem mass_eq (P : Gain.Profile) :
    ((rev P).map Fees.mass).sum = (Gain.mass P:ℝ) := by
  simp only [rev,List.map_reverse,List.sum_reverse,List.map_map,Function.comp_def,Gain.mass]
  induction P with
  | nil => simp
  | cons I P ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Rat.cast_add,ih]
    cases hk : I.2.2 <;> simp [Fees.mass,toSeg,one_div,hk]

theorem total_eq (P : Gain.Profile) (h : Good (rev P)) :
    R (rev P)=(Gain.mass P:ℝ) := (R_eq h).trans (mass_eq P)

theorem cost_eq {P : Gain.Profile} {L : List Interval} (he : rev P=L)
    (hg : Good L) (hs : Sorted L) : cost P=fee L := by
  rw [cost,he,exact_eq hg hs]

theorem rev_f : rev Gain.f=F := by norm_num [rev,toSeg,Gain.f,F]
theorem rev_f2 : rev Local6.f2=F2 := by norm_num [rev,toSeg,Local6.f2,F2]
theorem rev_f3 : rev Gain.f3=F3 := by norm_num [rev,toSeg,Gain.f3,F3]
theorem rev_d4 : rev Gain.d4=D4 := by norm_num [rev,toSeg,Gain.d4,D4]
theorem rev_d5 : rev Gain.d5=D := by norm_num [rev,toSeg,Gain.d5,D]
theorem rev_w : rev Gain.w=W := by norm_num [rev,toSeg,Gain.w,W]

theorem good_f : Good F ∧ Sorted F := by norm_num [F,Good,Sorted,Proper]
theorem good_f2 : Good F2 ∧ Sorted F2 := by norm_num [F2,Good,Sorted,Proper]
theorem good_f3 : Good F3 ∧ Sorted F3 := by norm_num [F3,Good,Sorted,Proper]
theorem good_d4 : Good D4 ∧ Sorted D4 := by norm_num [D4,Good,Sorted,Proper]
theorem good_d5 : Good D ∧ Sorted D := by norm_num [D,Good,Sorted,Proper]
theorem good_w : Good W ∧ Sorted W := by norm_num [W,Good,Sorted,Proper]

theorem cost_f : cost Gain.f=fee F := cost_eq rev_f good_f.1 good_f.2
theorem cost_f2 : cost Local6.f2=fee F2 := cost_eq rev_f2 good_f2.1 good_f2.2
theorem cost_f3 : cost Gain.f3=fee F3 := cost_eq rev_f3 good_f3.1 good_f3.2
theorem cost_d4 : cost Gain.d4=fee D4 := cost_eq rev_d4 good_d4.1 good_d4.2
theorem cost_d5 : cost Gain.d5=fee D := cost_eq rev_d5 good_d5.1 good_d5.2
theorem cost_w : cost Gain.w=fee W := cost_eq rev_w good_w.1 good_w.2

end FC.FeeBridge
#print axioms FC.FeeBridge.order_eq
#print axioms FC.FeeBridge.total_eq
#print axioms FC.FeeBridge.cost_f
#print axioms FC.FeeBridge.cost_f2
#print axioms FC.FeeBridge.cost_f3
#print axioms FC.FeeBridge.cost_d4
#print axioms FC.FeeBridge.cost_d5
#print axioms FC.FeeBridge.cost_w
