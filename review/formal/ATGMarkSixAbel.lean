import ATGMarkSixPeriod

/-! A one-sided partial summation estimate. For f(0)=0 and nonnegative last value, only a bound on upward increments is needed. The accompanying rational sum is exact. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Finset

theorem w_bounds (n : ℕ) : 0≤w n ∧ w n≤5 := by
  rw [w,Trace.digits]
  exact ⟨by positivity,by exact_mod_cast show n%6≤5 by omega⟩

theorem δ_bound (n : ℕ) : |δ n|≤5 := by unfold δ;split <;> norm_num

theorem abel_bound (n : ℕ) (f b : ℕ → ℝ) (h₀ : f 0=0)
    (hs : ∀ m<n, 0≤b (m+1) ∧ f (m+1)-f m≤b (m+1)) :
    -5*part n b ≤ part n (fun m => δ m*f m)-w n*f n ∧
      part n (fun m => δ m*f m)-w n*f n ≤ 5*(part n b-f n) := by
  induction n with
  | zero => simp [part,h₀]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun m hm => hs m (by omega))
    obtain ⟨h₃,h₄⟩ := hs n (Nat.lt_succ_self _)
    obtain ⟨h₅,h₆⟩ := w_bounds n
    have hu := mul_le_mul_of_nonneg_left h₄ h₅
    have hv := mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr h₆)
    have hw := mul_le_mul_of_nonneg_right h₆ h₃
    have ht := mul_nonneg h₅ h₃
    rw [part_step,part_step,jump]
    constructor <;> linarith only [h₁,h₂,hu,hv,hw,ht]

theorem abel_abs {n : ℕ} (h : 6∣n) (f b : ℕ → ℝ) (h₀ : f 0=0) (hn : 0≤f n)
    (hs : ∀ m<n, 0≤b (m+1) ∧ f (m+1)-f m≤b (m+1)) :
    |part n (fun m => δ m*f m)| ≤ 5*part n b := by
  have he := abel_bound n f b h₀ hs
  rw [w_six h,zero_mul,sub_zero] at he
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,hn]

def pairTerm (T m : ℕ) := (1:ℝ)/(T+1-m:ℕ)/m

theorem pair_sum (T : ℕ) : part T (pairTerm T)=2*H₀ T/((T:ℝ)+1) := by
  have he : part T (fun m => 1/(T+1-m:ℕ)) = H₀ T :=
    (part_flip T (fun m => 1/(m:ℝ))).symm
  calc
    _ = (H₀ T + part T (fun m => 1/(T+1-m:ℕ)))/((T:ℝ)+1) := by
      rw [H₀,part,part,←sum_add_distrib,sum_div]
      apply sum_congr rfl
      intro m hm
      obtain ⟨hm,ht⟩ := mem_Icc.mp hm
      have hp : 0<T+1-m := by omega
      have hsum : ((T+1-m:ℕ):ℝ)+m=T+1 := by exact_mod_cast show T+1-m+m=T+1 by omega
      unfold pairTerm
      field_simp
      linarith
    _ = _ := by rw [he];ring

theorem part_scale (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    part n (fun m => c*f m) = c*part n f := (mul_sum _ _ _).symm

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.abel_abs
#print axioms FC.Fibre.ATG.H.Six.pair_sum
