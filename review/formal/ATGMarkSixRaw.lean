import ATGMarkSixShift

/-! Exact scalar trace energy at a complete block. No estimate and no asymptotic statement is used here. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Finset

def H₀ (T : ℕ) := ∑ m∈Icc 1 T, (1:ℝ)/m
def Y (T : ℕ) := ∑ m∈Icc 1 T, oddWeight m/m
def Z (T : ℕ) := ∑ m∈Icc 1 T, oddWeight m*log m/m
def E (T : ℕ) :=
   5*((2*ell-G)*ρ T-2*Q T-ell*H₀ T)+ell*ρ T+2*bLog T*ρ T

theorem massK_eq (T : ℕ) : square T massK=5*ρ T-Y T := by
  rw [show square T massK=_ from max_square T δ δ ξ,ρ,Y,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  dsimp only
  rw [border_δ,ξ]
  ring

theorem massL_eq (T : ℕ) : square T massL=5*Q T-Z T := by
  rw [show square T massL=_ from max_square T δ δ (fun i => log i*ξ i),
    Q,Z,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  dsimp only
  rw [border_δ,ξ]
  ring

theorem oneK_eq {T : ℕ} (h : 6∣T) :
    square T oneK=5/2*H₀ T-(ρ T+Y T)/2 := by
  rw [show square T oneK=_ from max_square T δ (fun _ => 1) ξ]
  conv_rhs => rw [←zero_add (5/2*H₀ T-(ρ T+Y T)/2),←δ_total h]
  rw [H₀,ρ,Y,mul_sum,←sum_add_distrib,sum_div,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  dsimp only
  have hp : 0<m := (mem_Icc.mp hm).1
  rw [border_const hp,ξ]
  field_simp
  ring

theorem energy {N : ℕ} (h : 6∣N+1) :
    2*Trace.W N = centered (N+1) + (G-ell)*Y (N+1) + Z (N+1) + E (N+1) := by
  have hc := total_cancel (N+1)
  rw [cross_eq h,massK_eq,massL_eq,oneK_eq h] at hc
  rw [Trace.W,b_eq h,ρ_eq h,arc_eq h,cont_eq h,E]
  linear_combination hc

theorem energy_at {L : ℕ} (hL : 0<L) :
    2*Trace.W (6*L-1) = centered (6*L) + (G-ell)*Y (6*L) + Z (6*L) + E (6*L) := by
  rw [energy (by omega),show 6*L-1+1=6*L by omega]

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.energy_at
