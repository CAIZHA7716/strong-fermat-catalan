import ATGMarkSixTail

/-! The complete-block value is antitone. Its jumps at multiples of six are O(1/n), including the first one. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Finset

def base (n : ℕ) := D (6*(n/6))
def spread (T m : ℕ) := base (T-m)-base (T+m)

theorem step_identity (q : ℕ) :
    D (6*q)-D (6*(q+1)) =
      ∑ i∈Icc 1 (6:ℕ), (log (6*(q+1):ℕ)-log (((6*q:ℕ):ℝ)+i)) := by
  rw [D_block,D_block,b_block,b_block,fact_step,sum_sub_distrib,sum_const,Nat.card_Icc,
    Nat.add_sub_cancel,nsmul_eq_mul,←lf_diff,show 6*(q+1)=6*q+6 by ring]
  rw [show log (6*q+6:ℕ)=ell+log ((q:ℝ)+1) by
    rw [←show 6*(q+1)=6*q+6 by ring,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      ell,log_mul (by positivity) (by positivity)]]
  push_cast
  ring

theorem step_estimate (q : ℕ) :
    0≤D (6*q)-D (6*(q+1)) ∧ D (6*q)-D (6*(q+1)) ≤ 180/(6*(q+1):ℕ) := by
  let a := ((6*q:ℕ):ℝ)
  let b := ((6*(q+1):ℕ):ℝ)
  have hb : b=a+6 := by unfold a b;push_cast;ring
  have ha : 0≤a := by unfold a;positivity
  have h (i : ℕ) (hi : i∈Icc 1 (6:ℕ)) : 0≤log b-log (a+i) ∧ log b-log (a+i)≤30/b := by
    have hl : (1:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    have hu : (i:ℝ)≤6 := by exact_mod_cast (mem_Icc.mp hi).2
    have h₁ : 0<a+i := by linarith
    have h₂ : a+i≤b := by linarith
    have hh := log_step h₁ h₂
    refine ⟨hh.1,hh.2.trans ?_⟩
    rw [div_le_div_iff₀ h₁ (h₁.trans_le h₂)]
    have h₃ := mul_le_mul_of_nonneg_right (show b-(a+i)≤5 by linarith) (h₁.trans_le h₂).le
    linarith
  rw [step_identity]
  refine ⟨sum_nonneg (fun i hi => (h i hi).1),?_⟩
  have hh := sum_le_sum (s:=Icc 1 (6:ℕ)) (fun i hi => (h i hi).2)
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at hh
  exact hh.trans_eq (by change ((6:ℕ):ℝ)*(30/b)=180/b;push_cast;ring)

theorem base_step (n : ℕ) :
    0≤base n-base (n+1) ∧ base n-base (n+1)≤180/(n+1:ℕ) := by
  unfold base
  by_cases h : (n+1)/6=n/6
  · rw [h,sub_self]
    exact ⟨le_rfl,by positivity⟩
  have h₁ : (n+1)/6=n/6+1 := by omega
  rw [h₁]
  have he := step_estimate (n/6)
  have hn : 6*(n/6+1)=n+1 := by omega
  exact ⟨he.1,he.2.trans_eq (by rw [hn])⟩

theorem base_anti : Antitone base :=
  antitone_nat_of_succ_le (fun n => sub_nonneg.mp (base_step n).1)

theorem spread_pos (T m : ℕ) : 0≤spread T m := sub_nonneg.mpr (base_anti (by omega))

theorem spread_step {m T : ℕ} (h : m<T) :
    spread T (m+1)-spread T m≤360/(T-m:ℕ) := by
  have h₁ := (base_step (T-(m+1))).2
  rw [show T-(m+1)+1=T-m by omega] at h₁
  have h₂ := (base_step (T+m)).2
  have h₃ : (180:ℝ)/(T+m+1:ℕ)≤180/(T-m:ℕ) :=
    div_le_div_of_nonneg_left (by norm_num)
      (by exact_mod_cast show 0<T-m by omega) (by exact_mod_cast show T-m≤T+m+1 by omega)
  unfold spread
  rw [←Nat.add_assoc,show (360:ℝ)/(T-m:ℕ)=180/(T-m:ℕ)+180/(T-m:ℕ) by ring]
  linarith

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.base_step
#print axioms FC.Fibre.ATG.H.Six.spread_step
