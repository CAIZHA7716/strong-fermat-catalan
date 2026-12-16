import ATGMarkSixCenter

/-! The odd residues modulo six reduce to a single character modulo three. Duplication identifies the two independent Gamma ratios. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Finset

def ratio₁ := log (Gamma (5/6))-log (Gamma (1/6))
def evenChi (m : ℕ) := if 2∣m then chi (m/2) else 0

theorem dup_log {x : ℝ} (hx : 0<x) :
    log (Gamma x)+log (Gamma (x+1/2)) =
      log (Gamma (2*x)) + (1-2*x)*log 2 + log (√π) := by
  rw [←log_mul (Gamma_pos_of_pos hx).ne' (Gamma_pos_of_pos (by positivity)).ne',
    Gamma_mul_Gamma_add_half_of_pos hx,
    log_mul (mul_pos (Gamma_pos_of_pos (by positivity)) (by positivity)).ne'
      (by positivity),log_mul (Gamma_pos_of_pos (by positivity)).ne' (by positivity),
    log_rpow (by positivity)]

theorem ratio₁_eq : ratio₁ = 2*ratio-log 2/3 := by
  have h₁ := dup_log (x:=1/6) (by norm_num)
  have h₂ := dup_log (x:=1/3) (by norm_num)
  rw [show (1:ℝ)/6+1/2=2/3 by norm_num,show (2:ℝ)*(1/6)=1/3 by norm_num] at h₁
  rw [show (1:ℝ)/3+1/2=5/6 by norm_num,show (2:ℝ)*(1/3)=2/3 by norm_num] at h₂
  unfold ratio₁ ratio
  linarith

theorem chi_period (m : ℕ) : chi m=chi (m%6) := by
  simp only [chi,show m%6%3=m%3 by omega]

theorem even_period (m : ℕ) : evenChi m=evenChi (m%6) := by
  simp only [evenChi,chi,show (2∣m%6)↔(2∣m) by omega,show m%6/2%3=m/2%3 by omega]

theorem odd_decomp (m : ℕ) :
    oddWeight m=4*chi m+6*evenChi m ∧
    oddΓ (m%6)=ratio₁*chi m+(ratio₁+ratio)*evenChi m := by
  rw [chi_period,even_period]
  simp only [oddWeight,w,Trace.digits,show (6∣m)↔m%6=0 by omega]
  have hu : m%6<6 := by omega
  generalize m%6=r at hu ⊢
  interval_cases r <;> norm_num [oddΓ,ratio₁,ratio,evenChi,chi] <;> ring

theorem beta_even (L : ℕ) :
    (∑ m∈Icc 1 (6*L),evenChi m/m)=beta L/2 := by
  have hh := multiples (by decide : 0<2) (3*L) (fun i => chi (i/2)/i)
  rw [show 2*(3*L)=6*L by ring] at hh
  simp only [evenChi,ite_div,zero_div]
  rw [hh,beta,sum_div]
  apply sum_congr rfl
  intro m _
  rw [Nat.mul_div_cancel_left _ (by decide : 0<2)]
  push_cast
  ring

theorem deriv_even (L : ℕ) :
    (∑ m∈Icc 1 (6*L),evenChi m*log m/m)=
      (derivTerm L+log 2*beta L)/2 := by
  have hh := multiples (by decide : 0<2) (3*L) (fun i => chi (i/2)*log i/i)
  rw [show 2*(3*L)=6*L by ring] at hh
  simp only [evenChi,ite_mul,zero_mul,ite_div,zero_div]
  rw [hh,derivTerm,beta,mul_sum,←sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro m hm
  have hp : 0<m := (mem_Icc.mp hm).1
  rw [Nat.mul_div_cancel_left _ (by decide : 0<2)]
  push_cast
  rw [log_mul (by positivity) (by positivity)]
  ring

theorem Y_decomp (L : ℕ) : Y (6*L)=4*beta (2*L)+3*beta L := by
  have he : beta (2*L)=∑ m∈Icc 1 (6*L),chi m/m := by rw [beta,show 3*(2*L)=6*L by ring]
  rw [Y,he,show 3*beta L=6*(beta L/2) by ring,←beta_even L,
    mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [(odd_decomp m).1]
  ring

theorem Z_decomp (L : ℕ) :
    Z (6*L)=4*derivTerm (2*L)+3*(derivTerm L+log 2*beta L) := by
  have he : derivTerm (2*L)=∑ m∈Icc 1 (6*L),chi m*log m/m := by
    rw [derivTerm,show 3*(2*L)=6*L by ring]
  rw [Z,he,show 3*(derivTerm L+log 2*beta L)=6*((derivTerm L+log 2*beta L)/2) by ring,
    ←deriv_even L,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [(odd_decomp m).1]
  ring

theorem J_decomp (L : ℕ) :
    J (6*L)=ratio₁*beta (2*L)+(ratio₁+ratio)*(beta L/2) := by
  have he : beta (2*L)=∑ m∈Icc 1 (6*L),chi m/m := by rw [beta,show 3*(2*L)=6*L by ring]
  rw [J,he,←beta_even L,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [(odd_decomp m).2]
  ring

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.ratio₁_eq
#print axioms FC.Fibre.ATG.H.Six.Y_decomp
#print axioms FC.Fibre.ATG.H.Six.Z_decomp
#print axioms FC.Fibre.ATG.H.Six.J_decomp
