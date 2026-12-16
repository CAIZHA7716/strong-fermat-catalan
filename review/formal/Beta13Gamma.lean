import Beta13Zeta

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace FC.Fibre.ATG.H.Six.Beta
open Filter Set HurwitzZeta Complex
open scoped Topology Real

open Real.BohrMollerup

theorem U_zero : U 0=1/3 := by
  rw [←continuation zero_mem]
  refine tendsto_nhds_unique (converge.tendsto_at zero_mem) ?_
  simp [partialSum,pair,func]

theorem gamma_term (n : ℕ) :
    dsum n 0=((logGammaSeq (1/3) (n+1)-logGammaSeq (2/3) (n+1):ℝ):ℂ) := by
  have ht (i : ℕ) : dpair i 0=
      ((Real.log (2/3+i):ℝ):ℂ)-((Real.log (1/3+i):ℝ):ℂ) := by
    simp only [dpair,df,func,neg_zero,cpow_zero,neg_mul,one_mul]
    rw [add_comm (i:ℝ) (1/3),add_comm (i:ℝ) (2/3)]
    ring
  simp only [dsum,ht,Finset.sum_sub_distrib,df,func,neg_zero,cpow_zero,logGammaSeq]
  rw [show n+1+1=n+2 by omega]
  push_cast
  ring

theorem U_deriv_zero : deriv U 0= -(ratio:ℂ) := by
  have ht := ((tendsto_log_gamma (by norm_num : (0:ℝ)<1/3)).sub
    (tendsto_log_gamma (by norm_num : (0:ℝ)<2/3))).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique (dlimit zero_mem)
  have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  rw [show -(ratio:ℂ)=((Real.log (Real.Gamma (1/3))-Real.log (Real.Gamma (2/3)):ℝ):ℂ) by
    unfold ratio;push_cast;ring]
  exact hh.congr' (Eventually.of_forall fun n => (gamma_term n).symm)

end FC.Fibre.ATG.H.Six.Beta
#print axioms FC.Fibre.ATG.H.Six.Beta.U_zero
#print axioms FC.Fibre.ATG.H.Six.Beta.gamma_term
#print axioms FC.Fibre.ATG.H.Six.Beta.U_deriv_zero
