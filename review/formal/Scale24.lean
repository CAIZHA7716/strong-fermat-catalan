import Mahler
import Ledger

/-! Divide the integral cover polynomial by 64 when C is even and has
order >=6. The estimate uses the Mahler measure of an integral polynomial.
Primitivity is not required for the upper bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FC.Mahler
open Polynomial Real

def model (t : ℤ) (m : ℕ) : Polynomial ℤ :=
  C (-(m:ℤ))*X^24 + C (28*(m:ℤ)-t)*X^18 + C (-270*(m:ℤ))*X^12 +
    C (972*(m:ℤ))*X^6 + C (-729*(m:ℤ))*X^0

def normalized (t : ℤ) (N : ℕ) : Polynomial ℤ :=
  if N.factorization 2=0 then model (64*t) N else model t (N/64)

def complexModel (t : ℤ) (N : ℕ) : Polynomial ℂ :=
  (normalized t N).map (Int.castRingHom ℂ)

def credit (m : ℕ) : ℝ := if m=0 then 0 else 1/4

theorem map_model (t : ℤ) (m : ℕ) :
    (model t m).map (Int.castRingHom ℂ) =
      C (-(m:ℂ))*X^24 + C (28*(m:ℂ)-t)*X^18 + C (-270*(m:ℂ))*X^12 +
        C (972*(m:ℂ))*X^6 + C (-729*(m:ℂ))*X^0 := by
  simp only [model,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    map_X,map_C,Int.coe_castRingHom]
  push_cast
  rfl

theorem scaling (t : ℤ) {N : ℕ} (hn : 0<N) (h : 6≤N.factorization 2) :
    coverPoly (t:ℂ) N = C (64:ℂ) * complexModel t N := by
  have h64 : 64 ∣ N := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr
      (show 6≤N.factorization 2 from h)
  have he : (N:ℂ)=64*((N/64:ℕ):ℂ) := by exact_mod_cast (Nat.mul_div_cancel' h64).symm
  unfold complexModel normalized
  rw [ite_eq_right (show N.factorization 2≠0 by omega),map_model]
  unfold coverPoly
  rw [he]
  simp only [map_neg,map_sub,map_mul,map_ofNat]
  ring

theorem cover_ne_zero (t : ℤ) {N : ℕ} (hn : 0<N) : coverPoly t N ≠ 0 := by
  intro h
  have hh := congrArg (fun p : Polynomial ℂ => p.coeff 24) h
  simp only [coverPoly,coeff_add,coeff_C_mul_X_pow] at hh
  norm_num at hh
  exact hn.ne' hh

theorem log_scaling (t : ℤ) {N : ℕ} (hn : 0<N)
    (h : N.factorization 2=0 ∨ 6≤N.factorization 2) :
    (complexModel t N).logMahlerMeasure/24 + credit (N.factorization 2)*log 2 =
    (coverPoly t N).logMahlerMeasure/24 := by
  rcases h with h|h
  · unfold complexModel normalized
    rw [ite_eq_left h,map_model]
    simp [h,credit,coverPoly]
  have hs := scaling t hn h
  have hm : complexModel t N ≠ 0 := by
    intro hz
    exact cover_ne_zero t hn (hs.trans (by rw [hz,mul_zero]))
  rw [hs,logMahlerMeasure_C_mul (by norm_num) hm]
  have he : log ‖(64:ℂ)‖ = 6*log 2 := by
    have hw : ‖(64:ℂ)‖=(2:ℝ)^6 := by norm_num
    rw [hw,log_pow]
    norm_num
  rw [he,credit,ite_eq_right (show N.factorization 2≠0 by omega)]
  ring

end FC.Mahler
#print axioms FC.Mahler.scaling
#print axioms FC.Mahler.log_scaling
