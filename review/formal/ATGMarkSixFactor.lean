import ATGMarkSixJump
import Mathlib.Data.Nat.Choose.Factorization

/-! Prime-power convolution on integer cells. Legendre's formula gives log(n!)−6 log(⌊n/6⌋!), whose jumps are the local contact coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Finset

def primes (T : ℕ) := (range (T+1)).filter Nat.Prime
def lf (n : ℕ) := log n.factorial
def ell := log 6
def γ (m : ℕ) := δ m * log m - ell*(δ m-1)
def accum (m : ℕ) := lf m-6*lf (m/6)

theorem fact_step (n : ℕ) : lf (n+1)=lf n+log (n+1:ℝ) := by
  simp only [lf,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [log_mul (by positivity) (by positivity),add_comm]

theorem accum_step (n : ℕ) : accum (n+1)=accum n+γ (n+1) := by
  unfold γ accum
  by_cases h : 6∣n+1
  · have hn : (n+1)/6 = n/6+1 := by omega
    have hp : ((n:ℝ)+1) = 6*((n/6:ℕ)+1:ℝ) := by
      exact_mod_cast show n+1=6*(n/6+1) by omega
    rw [hn,fact_step n,fact_step (n/6),δ,ite_eq_left h,Nat.cast_add,Nat.cast_one,hp,
      log_mul (by positivity) (by positivity),ell]
    ring
  rw [δ,ite_eq_right h,fact_step,Nat.cast_add,Nat.cast_one,show (n+1)/6=n/6 by omega]
  ring

theorem γ_partial (n : ℕ) : (∑ m∈Icc 1 n,γ m) = accum n := by
  induction n with
  | zero => norm_num [accum,lf]
  | succ n ih => rw [sum_Icc_succ_top (by omega),ih,accum_step]

theorem lf_primes {n T : ℕ} (hn : n≤T) :
    lf n = ∑ p∈primes T, (∑ k∈range T, ((n/p^(k+1):ℕ):ℝ))*log p := by
  rw [lf,log_nat_eq_sum_factorization,Finsupp.sum]
  have hs : n.factorial.factorization.support ⊆ primes T := by
    intro p hp
    have hp' := Finsupp.mem_support_iff.mp hp
    have h₁ : p.Prime := by
      by_contra hh
      exact hp' (Nat.factorization_eq_zero_of_not_prime _ hh)
    have h₂ : p≤n := by
      by_contra! hh
      exact hp' (Nat.factorization_factorial_eq_zero_of_lt hh)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),h₁⟩
  rw [sum_subset hs (by
    intro p _ hp
    rw [Finsupp.notMem_support_iff.mp hp,Nat.cast_zero,zero_mul])]
  apply sum_congr rfl
  intro p hp
  have h := (mem_filter.mp hp).2
  rw [Nat.factorization_factorial h ((Nat.log_le_self p n).trans_lt (by omega : n<T+1)),
    sum_Ico_eq_sum_range,Nat.add_sub_cancel,Nat.cast_sum]
  simp only [Nat.add_comm 1]

theorem w_as_div (n : ℕ) : w n = n - 6*((n/6:ℕ):ℝ) := by
  rw [w,Trace.digits,eq_sub_iff_add_eq]
  exact_mod_cast Nat.mod_add_div n 6

theorem convolution {n T : ℕ} (hn : n≤T) :
    (∑ p∈primes T,(∑ k∈range T,w (n/p^(k+1)))*log p) = accum n := by
  rw [accum,lf_primes hn,lf_primes ((Nat.div_le_self n 6).trans hn),mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rw [←mul_assoc,←sub_mul,mul_sum,←sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [w_as_div,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm _ 6]

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.γ_partial
#print axioms FC.Fibre.ATG.H.Six.convolution
