import ATGMarkSixContact
import ATGMarkSixSquare

/-! Symmetrizing the fees cancels the logarithm of the smaller index before any limit is taken. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Finset

def diff (m n : ℕ) :=
  ξ m * (log (n-m:ℕ)-log (m-n:ℕ)-log (m+n:ℕ))
def cross (m n : ℕ) := δ m*δ n*diff m n
def arc (m n : ℕ) := δ m*δ n*ker (ξ m) (ξ n)
def cont (m n : ℕ) := δ m*γ n*ξ (max m n)
def massK (m n : ℕ) := δ m*δ n*ξ (max m n)
def massL (m n : ℕ) := δ m*δ n*(log (max m n:ℕ)*ξ (max m n))
def oneK (m n : ℕ) := δ m*1*ξ (max m n)

theorem ff_quot {x y : ℝ} (hy : y≠0) : ff (x/y)=x/y*(log x-log y) := by
  by_cases hx : x=0
  · simp [ff,hx]
  rw [ff,log_div hx hy]

theorem ker_order {m n : ℕ} (hm : 0<m) (hle : m≤n) :
    4*ker (ξ m) (ξ n) =
      -2*G*ξ n + diff m n + diff n m + 2*log m*ξ n := by
  have h₁ : (0:ℝ)<m := by positivity
  have h₂ : (0:ℝ)<n := by exact_mod_cast hm.trans_le hle
  have h₂' : ξ n≤ξ m := inv_anti₀ h₁ (by exact_mod_cast hle)
  have hm₁ : ξ m-ξ n=((n:ℝ)-m)/(m*n) := by unfold ξ;field_simp
  have hm₂ : ξ m+ξ n=((m:ℝ)+n)/(m*n) := by unfold ξ;field_simp;ring
  rw [ker,ks,kr,min_eq_right h₂',abs_of_nonneg (sub_nonneg.mpr h₂'),hm₁,hm₂,
    ff_quot (mul_pos h₁ h₂).ne',ff_quot (mul_pos h₁ h₂).ne',
    log_mul h₁.ne' h₂.ne',←hm₁,←hm₂]
  simp only [diff,Nat.sub_eq_zero_of_le hle,Nat.cast_zero,log_zero,Nat.cast_sub hle,
    Nat.add_comm n m,Nat.cast_add,ff,ξ,log_inv]
  ring

theorem ker_symm (a b : ℝ) : ker a b=ker b a := by
  rw [ker,ker,ks,ks,min_comm,abs_sub_comm,kr,kr,add_comm a b]

theorem ker_raw {m n : ℕ} (hm : 0<m) (hn : 0<n) :
    4*ker (ξ m) (ξ n) =
      -2*G*ξ (max m n) + diff m n + diff n m + 2*log (min m n:ℕ)*ξ (max m n) := by
  rcases le_total m n with h|h
  · rw [max_eq_right h,min_eq_left h]
    exact ker_order hm h
  rw [max_eq_left h,min_eq_right h,ker_symm,ker_order hn h]
  ring

theorem kernel_cancel {m n : ℕ} (hm : 0<m) (hn : 0<n) :
    4*arc m n-2*(cont m n+cont n m) =
      cross m n+cross n m + (4*ell-2*G)*massK m n - 2*massL m n -
        2*ell*(oneK m n+oneK n m) := by
  have hs : log (min m n:ℕ)+log (max m n:ℕ)=log m+log n := by
    rcases le_total m n with h|h
    · rw [max_eq_right h,min_eq_left h]
    rw [max_eq_left h,min_eq_right h,add_comm]
  unfold arc cont cross massK massL oneK γ
  rw [max_comm n m]
  have h := ker_raw hm hn
  rw [show log (min m n:ℕ)=log m+log n-log (max m n:ℕ) by linarith only [hs]] at h
  linear_combination δ m*δ n*h

theorem total_cancel (T : ℕ) :
    2*(square T arc-square T cont) =
      square T cross + (2*ell-G)*square T massK - square T massL -
        2*ell*square T oneK := by
  have h := square_congr (n:=T)
    (F:=fun m n => 4*arc m n-2*(cont m n+cont n m))
    (G:=fun m n => cross m n+cross n m + (4*ell-2*G)*massK m n - 2*massL m n -
        2*ell*(oneK m n+oneK n m)) (fun _ hm _ hn => kernel_cancel hm hn)
  simp only [square_add,square_sub,square_mul,square_swap T cont,
    square_swap T cross,square_swap T oneK] at h
  linarith only [h]

theorem cont_eq {N : ℕ} (h : 6∣N+1) :
    charges (Trace.pieces N) = square (N+1) cont := by
  rw [charge_cell,show square (N+1) cont=part (N+1) (fun m => border δ γ m*ξ m) from
    max_square _ δ γ ξ,max_parts,part_step N (fun m => part m δ*part m γ*(ξ m-ξ (m+1))),
    part_δ,w_six h,zero_mul,zero_mul,zero_mul,add_zero,add_zero]
  apply sum_congr rfl
  intro m _
  dsimp only
  rw [part_δ,show part m γ=accum m from γ_partial _,cellWeight]
  ring

theorem arc_eq {N : ℕ} (h : 6∣N+1) :
    Trace.A N = square (N+1) arc := by
  rw [a_eq h]
  simp only [aReal,square,arc,mul_sum,mul_assoc]

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.total_cancel
#print axioms FC.Fibre.ATG.H.Six.arc_eq
#print axioms FC.Fibre.ATG.H.Six.cont_eq
