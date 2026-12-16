import ATGMarkSixAbel
import ATGMarkSixSpread

/-! Both remainder terms in the logarithmic kernel are controlled by the same elementary reciprocal sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Finset

theorem spread_up {m T : ℕ} (h : m<T) :
    spread T (m+1)/(m+1:ℕ)-spread T m/m ≤ 360*pairTerm T (m+1) := by
  have hc : spread T m/(m+1:ℕ)≤spread T m/m := by
    by_cases hm : m=0
    · simp [hm,spread]
    exact div_le_div_of_nonneg_left (spread_pos T m) (by positivity)
      (by exact_mod_cast Nat.le_succ m)
  have hv := div_le_div_of_nonneg_right (spread_step h)
    (show 0≤((m+1:ℕ):ℝ) by positivity)
  rw [sub_div] at hv
  rw [pairTerm,show T+1-(m+1)=T-m by omega,
    show 360*((1:ℝ)/(T-m:ℕ)/(m+1:ℕ))=360/(T-m:ℕ)/(m+1:ℕ) by ring]
  linarith only [hc,hv]

theorem spread_abs {T : ℕ} (h : 6∣T) :
    |part T (fun m => δ m*(spread T m/m))| ≤ 1800*part T (pairTerm T) := by
  have hs := abel_abs h (fun m => spread T m/m) (fun m => 360*pairTerm T m)
    (by simp) (div_nonneg (spread_pos T T) (by positivity))
    (fun _ hm => ⟨by unfold pairTerm;positivity,spread_up hm⟩)
  rw [part_scale] at hs
  linarith only [hs]

theorem tail_abs (T : ℕ) :
    |part T (fun m => δ m*((tail (T-m)-tail (T+m))/m))| ≤
       10*tailC*part T (pairTerm T) := by
  rw [←part_scale]
  unfold part
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro m hm
  have hu := (mem_Icc.mp hm).2
  have hd : (0:ℝ)<((T-m:ℕ):ℝ)+1 := by positivity
  have hc := tailC_pos
  have hs := div_le_div_of_nonneg_left hc.le hd
    (show ((T-m:ℕ):ℝ)+1≤((T+m:ℕ):ℝ)+1 by gcongr;omega)
  have he : |tail (T-m)-tail (T+m)| ≤ 2*(tailC/(((T-m:ℕ):ℝ)+1)) := by
    refine (abs_sub _ _).trans ?_
    linarith only [tail_bound (T-m),tail_bound (T+m),hs]
  rw [abs_mul,abs_div,abs_of_nonneg (show 0≤(m:ℝ) from Nat.cast_nonneg m)]
  refine (mul_le_mul (δ_bound m) (div_le_div_of_nonneg_right he (by positivity))
    (by positivity) (by norm_num)).trans_eq ?_
  rw [pairTerm,show T+1-m=T-m+1 by omega,Nat.cast_add,Nat.cast_one]
  ring

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.spread_abs
#print axioms FC.Fibre.ATG.H.Six.tail_abs
