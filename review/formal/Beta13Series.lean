import Beta13Zeta

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace FC.Fibre.ATG.H.Six.Beta
open Filter Set HurwitzZeta Complex
open scoped Topology Real

open Finset

def group (f : ℕ → ℝ) (n : ℕ) := f (3*n+1)-f (3*n+2)
def invTerm (n : ℕ) : ℝ := (n:ℝ)⁻¹
def logTerm (n : ℕ) := Real.log n/n

theorem split_three (f : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 (3*n),chi m*f m=∑ i ∈ range n,group f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3*(n+1)=3*n+1+1+1 by omega,sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),ih,sum_range_succ]
    have h₁ : chi (3*n+1)=1 := by simp [chi,show (3*n+1)%3=1 by omega]
    have h₂ : chi (3*n+1+1)= -1 := by simp [chi,show (3*n+1+1)%3=2 by omega]
    have h₃ : chi (3*n+1+1+1)=0 := by simp [chi,show (3*n+1+1+1)%3=0 by omega]
    rw [h₁,h₂,h₃,group,show 3*n+1+1=3*n+2 by omega]
    ring

theorem beta_sum (n : ℕ) : beta n=∑ i ∈ range n,group invTerm i := by
  simpa only [beta,invTerm,div_eq_mul_inv] using split_three invTerm n

theorem deriv_sum (n : ℕ) : derivTerm n=∑ i ∈ range n,group logTerm i := by
  simpa only [derivTerm,logTerm,mul_div_assoc] using split_three logTerm n

theorem func_one (x : ℝ) : func 1 x=((x⁻¹:ℝ):ℂ) := by
  rw [func,cpow_neg,cpow_one,ofReal_inv]

theorem df_one (x : ℝ) : df 1 x=((-Real.log x/x:ℝ):ℂ) := by
  rw [df,func_one,ofReal_div,ofReal_neg,ofReal_inv]
  ring

theorem value_one (n : ℕ) : pair n 1=((3*group invTerm n:ℝ):ℂ) := by
  rw [pair,func_one,func_one,←ofReal_sub,group,invTerm,invTerm]
  apply congrArg Complex.ofReal
  push_cast
  rw [show (n:ℝ)+1/3=(3*n+1)/3 by ring,show (n:ℝ)+2/3=(3*n+2)/3 by ring]
  rw [inv_div,inv_div]
  ring

theorem log_third {x : ℝ} (hx : 0<x) :
    -Real.log (x/3)/(x/3) = 3*(Real.log 3*x⁻¹ - Real.log x/x) := by
  rw [Real.log_div hx.ne' (by norm_num)]
  field_simp
  ring

theorem value_deriv (n : ℕ) :
    dpair n 1=((3*(Real.log 3*group invTerm n-group logTerm n):ℝ):ℂ) := by
  rw [dpair,df_one,df_one,←ofReal_sub,group,group,invTerm,invTerm,logTerm,logTerm]
  apply congrArg Complex.ofReal
  push_cast
  rw [show (n:ℝ)+1/3=(3*n+1)/3 by ring,show (n:ℝ)+2/3=(3*n+2)/3 by ring,
    log_third (by positivity),log_third (by positivity)]
  ring

theorem formula (n : ℕ) :
    (partialSum n 1).re=3*beta (n+2)+((n:ℝ)+1)⁻¹/3 := by
  simp only [partialSum,value_one,func_one,←ofReal_sum,←Finset.mul_sum,
    ←beta_sum,add_re,ofReal_re]
  rw [←show ((3:ℝ):ℂ)=3 by norm_num,div_ofReal_re,ofReal_re]

theorem dformula (n : ℕ) :
    (dsum n 1).re=3*(Real.log 3*beta (n+2)-derivTerm (n+2))+
      (-Real.log (n+1)/(n+1))/3 := by
  simp only [dsum,value_deriv,df_one,←ofReal_sum,←Finset.mul_sum,Finset.sum_sub_distrib,
    ←beta_sum,←deriv_sum,add_re,ofReal_re]
  rw [←show ((3:ℝ):ℂ)=3 by norm_num,div_ofReal_re,ofReal_re]

end FC.Fibre.ATG.H.Six.Beta
#print axioms FC.Fibre.ATG.H.Six.Beta.split_three
#print axioms FC.Fibre.ATG.H.Six.Beta.beta_sum
#print axioms FC.Fibre.ATG.H.Six.Beta.deriv_sum
#print axioms FC.Fibre.ATG.H.Six.Beta.func_one
#print axioms FC.Fibre.ATG.H.Six.Beta.df_one
#print axioms FC.Fibre.ATG.H.Six.Beta.value_one
#print axioms FC.Fibre.ATG.H.Six.Beta.log_third
#print axioms FC.Fibre.ATG.H.Six.Beta.value_deriv
#print axioms FC.Fibre.ATG.H.Six.Beta.formula
#print axioms FC.Fibre.ATG.H.Six.Beta.dformula
