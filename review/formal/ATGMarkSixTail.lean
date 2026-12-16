import ATGMarkSixGamma

/-! The residue correction has an O(1/(k+1)) error, including k=0. The six small indices are absorbed in one explicit nonnegative constant. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Finset BohrMollerup

theorem lf_diff (n r : ℕ) :
    lf (n+r)-lf n = ∑ i∈Icc 1 r,log ((n:ℝ)+i) := by
  have he := part_split (Nat.le_add_right n r) (fun k => log k)
  simp only [part,log_part,Nat.add_sub_cancel_left,Nat.cast_add] at he
  linarith

theorem lf_near {r q : ℕ} (hr' : r<6) (hq : 0<q) :
    |lf (6*q+r)-lf (6*q)-r*log (6*q:ℕ)| ≤ 5/q := by
  have he : lf (6*q+r)-lf (6*q)-r*log (6*q:ℕ)=
      ∑ i∈Icc 1 r, (log (((6*q:ℕ):ℝ)+i)-log (6*q:ℕ)) := by
    rw [lf_diff,sum_sub_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  rw [he]
  calc
    _ ≤ ∑ i∈Icc 1 r,|log (((6*q:ℕ):ℝ)+i)-log (6*q:ℕ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i∈Icc 1 r,(1:ℝ)/q := by
      apply sum_le_sum
      intro i hi
      have hh := log_step (x:=((6*q:ℕ):ℝ)) (by positivity)
        (show ((6*q:ℕ):ℝ)≤((6*q:ℕ):ℝ)+i from le_add_of_nonneg_right (by positivity))
      rw [abs_of_nonneg hh.1]
      refine hh.2.trans ?_
      rw [add_sub_cancel_left]
      push_cast
      field_simp
      have hle : (i:ℝ)≤5 := by exact_mod_cast show i≤5 from (mem_Icc.mp hi).2.trans (by omega)
      linarith
    _ ≤ _ := by
      rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast show r≤5 by omega) (by positivity)

theorem tail_large {r q : ℕ} (hr : r<6) (hq : 0<q) :
    |tail (6*q+r)| ≤ 11/q := by
  by_cases h : r=0
  · subst r
    rw [tail,show (6*q+0)/6=q by omega,show (6*q+0)%6=0 by omega,add_zero,shift,
      ite_eq_left rfl,sub_self,sub_zero,abs_zero]
    positivity
  have h₁ := lf_near hr hq
  have hp : 0<r := Nat.pos_of_ne_zero h
  have h₂ := gamma_bounds (x:=(r:ℝ)/6) (by positivity)
    (by have hl : (r:ℝ)≤5 := by exact_mod_cast show r≤5 by omega
        linarith) hq
  rw [tail_res hp hr hq]
  rw [abs_le] at h₁ ⊢
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

def tailC := 132+∑ k∈range 6,|tail k| * ((k:ℝ)+1)

theorem tailC_large : 132≤tailC := le_add_of_nonneg_right (by positivity)
theorem tailC_pos : 0<tailC := by linarith [tailC_large]

theorem tail_bound (k : ℕ) : |tail k|≤tailC/((k:ℝ)+1) := by
  by_cases h : k<6
  · rw [le_div_iff₀ (by positivity)]
    exact (single_le_sum (f:=fun i => |tail i| * ((i:ℝ)+1)) (fun _ _ => by positivity)
      (mem_range.mpr h)).trans (le_add_of_nonneg_left (by norm_num))
  have hq : 0<k/6 := by omega
  have he := tail_large (Nat.mod_lt k (by decide : 0<6)) hq
  rw [Nat.div_add_mod] at he
  refine he.trans ?_
  have hi : (k:ℝ)+1 ≤ 12*((k/6:ℕ):ℝ) := by exact_mod_cast show k+1≤12*(k/6) by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hd := mul_le_mul_of_nonneg_right tailC_large (show 0≤((k/6:ℕ):ℝ) by positivity)
  linarith

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.tail_bound
