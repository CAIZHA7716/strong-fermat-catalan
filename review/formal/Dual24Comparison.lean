import ThirteenEnd

/-! The two 24-sheeted comparisons at exponent 13. Absolute values
of B and C are used throughout the final real estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Thirteen.Dual
open Jet Fibre Refined Real

variable {A B C a b c : ℕ}

def bTop (B : ℕ) := lg B/24 + log 6/4 + 0.02626
def bEstimate (B C : ℕ) := Nonempty (Ledger B C 13 0.048494 κ (-0.008) 0.245
  (bTop B + Fees.fee layers))

def cEstimate (A B C : ℕ) (err : ℝ) :=
  0.052056 * lg C ≤ ht A B C/24 + 0.685 + err

def bothC (A B C : ℕ) :=
  cEstimate A B C 0.337 ∧ (50000*C ≤ B → cEstimate A B C 0.007)

theorem big_log : log 300000000001 < 26.44 := by
  have hr := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<300000000001/(3*(2*5)^11))
  rw [log_div (by norm_num) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow,log_mul (by norm_num) (by norm_num)] at hr
  norm_num only [Nat.cast_ofNat] at hr
  linarith only [hr,Fees.log5.2,log_two_lt_d9,log_three_lt_d9]

theorem force_ratio (hp : Primitive A B C) (hh : 288*log 2 ≤ ht A B C)
    (h : bothC A B C) :
    300000000000*C ≤ B ∧ ht A B C ≤ lg B + 1/50000 ∧ cEstimate A B C 0.007 := by
  have he := hp.2.2.2.2.2.2
  have hC : 0 < (C:ℝ) := by exact_mod_cast hp.2.2.1
  have h₀ : 50000*C ≤ B := by
    by_contra! hm
    have hb : mx A B C ≤ 3^10*C := by unfold mx;omega
    have h1 := lg_le hb
    have hg := h.1
    unfold cEstimate ht lg at hg
    unfold ht lg at hh
    unfold lg at h1
    rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) hC.ne',log_pow] at h1
    norm_num only [Nat.cast_ofNat] at h1
    linarith only [hh,hg,h1,log_two_gt_d9,log_three_lt_d9]
  have hf := h.2 h₀
  refine ⟨?_,?_,hf⟩
  · by_contra! hm
    have hb : mx A B C ≤ 300000000001*C := by unfold mx;omega
    have h1 := lg_le hb
    unfold cEstimate ht lg at hf
    unfold ht lg at hh
    unfold lg at h1
    rw [Nat.cast_mul,log_mul (by positivity) hC.ne'] at h1
    norm_num only [Nat.cast_ofNat] at h1
    linarith only [hh,hf,h1,log_two_gt_d9,big_log]
  · have h₁ : 50000*mx A B C ≤ 50001*B := by unfold mx;omega
    have hb : (mx A B C:ℝ)≤(1+1/50000)*(B:ℝ) := by
      have he' : 50000*(mx A B C:ℝ) ≤ 50001*(B:ℝ) := by exact_mod_cast h₁
      linarith only [he']
    have hB : 0<(B:ℝ) := by exact_mod_cast hp.2.1
    have ht := log_le_log (by exact_mod_cast mxpos hp) hb
    rw [log_mul (by norm_num) hB.ne'] at ht
    unfold FC.ht lg
    linarith only [ht,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1+1/50000)]

theorem contradict (hh : 288*log 2 ≤ ht A B C) (hc : cEstimate A B C 0.007)
    (hb : ht A B C ≤ lg B + 1/50000) (hu : bEstimate B C) : False := by
  obtain ⟨s⟩ := hu
  have hx := s.combine (by decide)
  have hr := rare_bound C 13
  norm_num only [Nat.cast_ofNat] at hr
  rw [bTop,Fees.l6,ratio.2.1] at hx
  unfold cEstimate at hc
  linarith only [hh,hc,hb,hx,hr,cost_u,log_three_lt_d9,log_two_gt_d9,log_two_lt_d9]

theorem bound (hp : Primitive A B C) (hC : bothC A B C)
    (hB : 300000000000*C≤B → bEstimate B C) :
    Box 288 A B C ∧ C < 2^260 := by
  have h : ht A B C < 288*log 2 := by
    by_contra! hh
    obtain ⟨hj,hb,hc⟩ := force_ratio hp hh hC
    exact contradict hh hc hb (hB hj)
  refine ⟨ht_bound hp (by norm_num only [Nat.cast_ofNat];exact h),small_power hp.2.2.1 ?_⟩
  have h₀ := hC.1
  unfold cEstimate at h₀
  norm_num only [Nat.cast_ofNat]
  linarith only [h,h₀,log_two_gt_d9]

theorem bounds (h : ATG.Principle) (hp : Primitive (a^2) (b^3) (c^13))
    (hC : (a^2+c^13=b^3 ∧ Shape c) ∨ bothC (a^2) (b^3) (c^13))
    (hB : 300000000000*c^13 ≤ b^3 → bEstimate (b^3) (c^13)) :
    Box 288 (a^2) (b^3) (c^13) ∧ b < 2^96 ∧ c < 2^20 := by
  have h₂ : Box 288 (a^2) (b^3) (c^13) ∧ c^13<2^260 := by
    rcases hC with ⟨he,hs⟩|hc
    · have small := safe_bound (basicSources h) hp (by omega) (shape_safe hs)
      unfold Box mx
      omega
    · exact bound hp hc hB
  refine ⟨h₂.1,?_,?_⟩
  · by_contra! hb
    have h₃ := Nat.pow_le_pow_left hb 3
    rw [←pow_mul,show 96*3=288 by decide] at h₃
    unfold Box mx at h₂
    omega
  · by_contra! hc
    have h₃ := Nat.pow_le_pow_left hc 13
    rw [←pow_mul,show 20*13=260 by decide] at h₃
    exact h₂.2.not_ge h₃

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.force_ratio
#print axioms FC.Thirteen.Dual.bound
#print axioms FC.Thirteen.Dual.bounds
