import ATGMarkJointRun

/-! The change-of-parameter and embedding costs telescope during both types of layer. One copy of the square moment remains per row. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Matrix Finset

namespace Joint
variable {E : Type} [Field E] {e : ℕ} {v : Val E}
variable {A L : Type} [CommRing A] [CommRing L] {x a : ℝ}

def debt (n : ℕ) (d x : ℝ) (j k : ℕ) :=
  d*x*∑ i : Ix n,((k+j*i.val : ℕ):ℝ)^2
def held (n : ℕ) (d x : ℝ) (j k b r : ℕ) :=
  d*x*∑ i : Ix n,((k+j*i.val+cap b r i : ℕ):ℝ)^2

theorem held_step {n : ℕ} (d x : ℝ) (j k b : ℕ) (i : Ix n) (hi : b≤ i.val) :
    held n d x j k b i.val-held n d x j k b (i.val+1)=
      d*Change.different (k+j*i.val+b) x := by
  rw [held,held,←mul_sub,←sum_sub_distrib,sum_eq_single i]
  · rw [cap_step,ite_eq_left rfl]
    have he : cap b (i.val+1) i=b := by simp [cap,min_eq_left hi]
    rw [he,←add_assoc,Nat.cast_add_one,Change.different]
    ring
  · intro l _ h
    rw [cap_step,ite_eq_right (Ne.symm h),add_zero,sub_self]
  exact fun h => (h (mem_univ _)).elim

namespace Change
theorem append {W : Type} (l m : List (Request A L v W)) (x : ℝ) :
    correction (l++m) x=correction l x+correction m x := by
  simp [correction]
end Change

open Change
variable (n : ℕ) (p : Place A L v) (T : Two L) (j k : ℕ) (d x : ℝ)

theorem rows_eq (b r : ℕ) (hr : r≤n+1) (hb : b≤r) :
    correction (rows n p T j k d b r) x =
      held n d x j k b r - held n d x j k b (n+1) := by
  induction hr using Nat.decreasingInduction with
  | self => simp [rows,correction]
  | of_succ r hr ih =>
    rw [rows_step _ _ _ _ _ _ _ hr,append,ih (by omega)]
    have he := held_step d x j k b (⟨r,hr⟩ : Ix n) hb
    simp only [correction,List.map_singleton,List.sum_singleton,request]
    dsimp only at he
    linarith

theorem held_zero : held n d x j k 0 (n+1)=debt n d x j k := by
  simp [held,debt,cap_top]

theorem scalar_eq :
    correction (rows n p T j k d 0 0) x=debt n d x j (k+1)-debt n d x j k := by
  rw [rows_eq _ _ _ _ _ _ _ _ _ (Nat.zero_le _) le_rfl,held_zero]
  simp only [held,debt,cap_zero,show ∀ m : ℕ,k+j*m+1=k+1+j*m by intro m;omega]

theorem offset_eq {m : ℕ} (hm : m≤n) :
    correction (degree n p T j k d m) x=held n d x j k m (n+1)-debt n d x j k := by
  induction m with
  | zero => simp [degree,correction,held_zero]
  | succ m ih =>
    rw [degree,List.range_succ,List.flatMap_append,List.flatMap_singleton,append,
      rows_eq _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    rw [degree] at ih
    rw [ih (by omega)]
    have he : held n d x j k m (m+1)=held n d x j k (m+1) (n+1) := by
      simp only [held,cap_bottom,cap_top]
    rw [he]
    ring

theorem degree_eq :
    correction (degree n p T j k d n) x=debt n d x (j+1) k-debt n d x j k := by
  rw [offset_eq _ _ _ _ _ _ _ le_rfl]
  have he (i : Ix n) : min n i.val=i.val := min_eq_right (Nat.le_of_lt_succ i.isLt)
  simp only [held,debt,cap_top,he,add_mul,one_mul,add_assoc]

end Joint

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Joint.scalar_eq
#print axioms FC.Fibre.ATG.H.Power.Joint.degree_eq
