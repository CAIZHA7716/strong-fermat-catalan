import Mathlib.Tactic.FinCases
import ATGMarkPoly

/-! Triangular substitution and parameter filtration. The intertwining identity B diag(π,1) = diag(π,1) B′ gives all entrywise divisibilities at once. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Polynomial

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

def dil (x : R) : Two R := !![x,0;0,1]

theorem ρ_map (n : ℕ) (f : R →+* S) (B : Two R) :
    ρ n (B.map f) = (ρ n B).map f := by
  ext i j
  simp only [ρ,Matrix.map_apply,Matrix.of_apply,←coeff_map,row,lin,Polynomial.map_mul,
    Polynomial.map_add,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]

theorem ρ_dil (n : ℕ) (x : R) :
    ρ n (dil x) = Matrix.diagonal (fun i : Ix n => x^i.val) := by
  ext i j
  simp [ρ,row,lin,dil,mul_pow,Matrix.diagonal_apply,Fin.ext_iff]
  rw [←map_pow,coeff_C_mul_X_pow]
  split <;> simp_all only [ite_true,ite_false,eq_comm]

theorem ρ_one (n : ℕ) : ρ n (1:Two R)=1 := by
  have he : (1:Two R)=dil 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dil]
  rw [he,ρ_dil]
  simp

theorem dil_map (x : R) (f : R →+* S) : (dil x).map f = dil (f x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dil]

theorem ρ_lower {B : Two R} (h : B 0 1=0) (i j : Ix n) :
    ρ n B i j = B 0 0^i.val *
      (if i.val≤j.val then (lin B 1^(n-i.val)).coeff (j.val-i.val) else 0) := by
  simp only [ρ,Matrix.of_apply,row,show lin B 0=C (B 0 0)*X by simp [lin,h]]
  rw [mul_pow,←map_pow,mul_assoc,coeff_C_mul,coeff_X_pow_mul']

theorem ρ_diag {B : Two R} (h : B 0 1=0) (i : Ix n) :
    ρ n B i i = B 0 0^i.val * B 1 1^(n-i.val) := by
  rw [ρ_lower h,ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
  simp [lin]

theorem ρ_zero {B : Two R} (h : B 0 1=0) {i j : Ix n} (hle : j < i) :
    ρ n B i j=0 := by
  rw [ρ_lower h,ite_eq_right (not_le.mpr (show j.val < i.val from hle)),mul_zero]

theorem exchange {B : Two R} {π : R} (h : π∣B 0 1) :
    ∃ D : Two R, B*dil π=dil π*D := by
  obtain ⟨c,hc⟩ := h
  refine ⟨!![B 0 0,c; B 1 0*π,B 1 1],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,dil,hc,mul_comm]

theorem ρ_div {B : Two R} {π : R} (h : π∣B 0 1) (i j : Ix n) :
    π^i.val ∣ ρ n B i j * π^j.val := by
  obtain ⟨D,hD⟩ := exchange h
  have he := congrArg (ρ n) hD
  rw [ρ_mul,ρ_mul,ρ_dil] at he
  have he' := congrArg (fun M => M i j) he
  exact ⟨ρ n D i j,by simpa only [Matrix.mul_diagonal,Matrix.diagonal_mul] using he'⟩

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.ρ_map
#print axioms FC.Fibre.ATG.H.Power.ρ_one
#print axioms FC.Fibre.ATG.H.Power.ρ_diag
#print axioms FC.Fibre.ATG.H.Power.ρ_div
