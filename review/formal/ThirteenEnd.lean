import Six13
import Height13
import ATGCovers
import ThirteenCost

/-! From the sharper 24-point comparison in the large-ratio range
to a uniform 35-bit bound. The exceptional six-point shape needs
only the original [1,4) comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Thirteen
open Refined Fibre Real

theorem basicSources (h : ATG.Principle) : Sources where
  cover24 := by
    intro a b c hp hc t hb ha hall
    have hm : mx (a^2) (b^3) (c^13) ≤ 2*b^3 := by
      have he := hp.2.2.2.2.2.2
      unfold mx
      omega
    have ht := Project24.tests (h.high 13).toJets le_rfl a b c 13 le_rfl hp hm t hb ha hall
    exact Fibre.read24 le_rfl (Test.realize ht (fun _ hq _ _ _ => Test.test24 hq))
  cover6plus := Six13.cover6plus h
  cover6minus := Six13.cover6minus h

theorem exceptional (h : ATG.Principle) {a b c : ℕ}
    (hp : Primitive (a^2) (b^3) (c^13)) (he : a^2+c^13=b^3) (hs : Shape c) :
    c<2^17 := by
  have hb := safe_bound (basicSources h) hp (by omega) (shape_safe hs)
  by_contra! hge
  have hr := Nat.pow_le_pow_left hge 13
  rw [← pow_mul,show 17*13=221 by decide] at hr
  omega

theorem gap {A B C : ℕ} (hp : Primitive A B C)
    (h : 470*log 2 ≤ ht A B C) (h6 : 0.174*lg C < ht A B C/6+0.46645) :
    50000*C ≤ B ∧ ht A B C ≤ lg B + 1/50000 := by
  have he := hp.2.2.2.2.2.2
  have hBC : 50000*C≤B := by
    by_contra! hg
    have hm : mx A B C ≤ 3^10*C := by unfold mx;omega
    have hs := lg_le hm
    have hC : 0 < (C:ℝ) := by exact_mod_cast hp.2.2.1
    unfold ht lg at h h6
    unfold lg at hs
    rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) hC.ne',log_pow] at hs
    norm_num only [Nat.cast_ofNat] at hs
    linarith only [h,h6,hs,log_two_gt_d9,log_three_lt_d9]
  refine ⟨hBC,?_⟩
  have hm : (mx A B C:ℝ)≤(1+1/50000)*(B:ℝ) := by
    have hm' : 50000*mx A B C ≤ 50001*B := by unfold mx;omega
    have ht : (50000:ℝ)*mx A B C ≤ 50001*(B:ℝ) := by exact_mod_cast hm'
    linarith only [ht]
  have hB : 0<(B:ℝ) := by exact_mod_cast hp.2.1
  have hs := log_le_log (by exact_mod_cast mxpos hp) hm
  rw [log_mul (by norm_num) hB.ne'] at hs
  unfold ht lg
  linarith only [hs,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1+1/50000)]

def upper (B : ℕ) := lg B/24 + log 6/4 + 0.130
def Budget (B C : ℕ) := Nonempty (Ledger B C 13 0.048494 κ (-0.008) 0.245
  (upper B + Fees.fee layers))

theorem conflict {A B C : ℕ} (h : 470*log 2 ≤ ht A B C)
    (h6 : 0.174*lg C < ht A B C/6+0.46645)
    (hb : ht A B C ≤ lg B + 1/50000) (hu : Budget B C) : False := by
  obtain ⟨s⟩ := hu
  have hx := s.combine (by decide)
  have hr := rare_bound C 13
  norm_num only [Nat.cast_ofNat] at hr
  rw [upper,Fees.l6,ratio.2.1] at hx
  linarith only [h,h6,hb,hx,hr,cost_u,log_three_lt_d9,log_two_gt_d9,log_two_lt_d9]

theorem bound_of_budget (h : ATG.Principle) {a b c : ℕ}
    (hp : Primitive (a^2) (b^3) (c^13))
    (obtainBudget : 50000*c^13≤b^3 → Budget (b^3) (c^13)) : c<2^35 := by
  rcases Six13.bound h hp with ⟨he,hs⟩|h6
  · exact lt_trans (exceptional h hp he hs) (by decide)
  have hm : ht (a^2) (b^3) (c^13) < 470*log 2 := by
    by_contra! hh
    obtain ⟨hj,hb⟩ := gap hp hh h6
    exact conflict hh h6 hb (obtainBudget hj)
  have hs : lg (c^13) < (455:ℕ)*log 2 := by
    norm_num only [Nat.cast_ofNat]
    linarith only [hm,h6,log_two_gt_d9]
  by_contra! hg
  have hw := Nat.pow_le_pow_left hg 13
  rw [← pow_mul,show 35*13=455 by decide] at hw
  exact (Nat.not_lt_of_ge hw) (small_power hp.2.2.1 hs)

end FC.Thirteen
#print axioms FC.Thirteen.exceptional
#print axioms FC.Thirteen.gap
#print axioms FC.Thirteen.conflict
#print axioms FC.Thirteen.bound_of_budget
