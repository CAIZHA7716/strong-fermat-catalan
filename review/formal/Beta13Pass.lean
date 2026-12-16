import Beta13Functional
import Beta13Series

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace FC.Fibre.ATG.H.Six.Beta
open Filter Set HurwitzZeta Complex
open scoped Topology Real

def b := (U 1).re/3
def z := Real.log 3*b-(deriv U 1).re/3
theorem real_identity :
    (Real.eulerMascheroniConstant+Real.log (2*π)+3*ratio)*b+z=0 := by
  have he := congrArg Complex.re identity
  rw [←show ((3:ℝ):ℂ)=3 by norm_num,←ofReal_mul,←ofReal_add,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at he
  unfold scale at he
  unfold z b
  linear_combination -he/3

theorem nat_lim : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem beta_lim : Tendsto beta atTop (𝓝 b) := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (converge.tendsto_at one_mem)
  rw [continuation one_mem] at ht
  have hc := (ht.sub (nat_lim.inv_tendsto_atTop.div_const 3)).div_const (3:ℝ)
  rw [zero_div,sub_zero] at hc
  apply (tendsto_add_atTop_iff_nat 2).mp
  refine hc.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,formula,Pi.inv_apply]
  ring

theorem deriv_lim : Tendsto derivTerm atTop (𝓝 z) := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (dlimit one_mem)
  have hzero := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp nat_lim).neg
  have hb := ((tendsto_add_atTop_iff_nat 2).mpr beta_lim).const_mul (Real.log 3)
  have hc := hb.sub ((ht.sub (hzero.div_const 3)).div_const (3:ℝ))
  rw [neg_zero,zero_div,sub_zero] at hc
  apply (tendsto_add_atTop_iff_nat 2).mp
  refine hc.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,dformula,id_eq]
  ring

end FC.Fibre.ATG.H.Six.Beta
#print axioms FC.Fibre.ATG.H.Six.Beta.real_identity
#print axioms FC.Fibre.ATG.H.Six.Beta.nat_lim
#print axioms FC.Fibre.ATG.H.Six.Beta.beta_lim
#print axioms FC.Fibre.ATG.H.Six.Beta.deriv_lim
