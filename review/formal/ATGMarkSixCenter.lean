import ATGMarkSixRemainder

/-! The difference of two residue shifts gives the log-Gamma odd part. Every other centered contribution is bounded explicitly by a constant times H_T/(T+1). -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Finset

def oddΓ (r : ℕ) := if r=0 then 0 else
   log (Gamma (((6-r:ℕ):ℝ)/6))-log (Gamma (r/6))
def J (T : ℕ) := ∑ m∈Icc 1 T,oddΓ (m%6)/m
def U (T : ℕ) := centered T-ell*Y T-6*J T

theorem shift_diff {m T : ℕ} (h : 6∣T) (hm : m≤T) :
    δ m*(shift ((T-m)%6)-shift ((T+m)%6)) =
      ell*oddWeight m+6*oddΓ (m%6) := by
  rw [show (T+m)%6=m%6 by omega]
  by_cases hm₀ : 6∣m
  · rw [show (T-m)%6=0 by omega,show m%6=0 by omega]
    simp [oddWeight,oddΓ,hm₀]
  have hr : m%6≠0 := by omega
  have hs : 6-m%6≠0 := by omega
  rw [show (T-m)%6=6-m%6 by omega]
  simp only [δ,oddWeight,oddΓ,shift,w,Trace.digits,hm₀,hr,hs,ite_false,
    Nat.cast_sub (show m%6≤6 by omega),Nat.cast_ofNat]
  ring

theorem U_eq {T : ℕ} (h : 6∣T) :
    U T=part T (fun m => δ m*(spread T m/m))+
        part T (fun m => δ m*((tail (T-m)-tail (T+m))/m)) := by
  rw [U,centered,Y,J,part,part,mul_sum,mul_sum,←sum_sub_distrib,
    ←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  have he := shift_diff h (mem_Icc.mp hm).2
  unfold spread base tail
  linear_combination (1/(m:ℝ))*he

theorem U_bound {T : ℕ} (h : 6∣T) :
    |U T| ≤ (1800+10*tailC)*(2*H₀ T/((T:ℝ)+1)) := by
  rw [U_eq h,←pair_sum,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (spread_abs h) (tail_abs T))

theorem energy_split {L : ℕ} (hL : 0<L) :
    2*Trace.W (6*L-1) =
      G*Y (6*L)+Z (6*L)+6*J (6*L)+U (6*L)+E (6*L) := by
  rw [energy_at hL,U]
  ring

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.U_bound
#print axioms FC.Fibre.ATG.H.Six.energy_split
