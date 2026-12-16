import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-! The ordinary row symmetric power, with the dual monomial columns. Coefficient extraction introduces no denominators, even above primes dividing a binomial coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Polynomial

abbrev Two (R : Type) := Matrix (Fin 2) (Fin 2) R
abbrev Ix (n : ℕ) := Fin (n+1)
abbrev Block (n : ℕ) (R : Type) := Matrix (Ix n) (Ix n) R

variable {R S : Type} [CommRing R] [CommRing S]
variable {n : ℕ}
def lin (B : Two R) (i : Fin 2) := C (B i 0)*X + C (B i 1)
def row (B : Two R) (i : Ix n) := lin B 0^i.val * lin B 1^(n-i.val)
def ρ (n : ℕ) (B : Two R) : Block n R := Matrix.of fun i j => (row B i).coeff j.val

theorem lin_deg (B : Two R) (i : Fin 2) : (lin B i).natDegree≤1 := by
  apply natDegree_add_le_of_degree_le
  · simpa only [pow_one] using natDegree_C_mul_X_pow_le (B i 0) 1
  · simp

theorem lin_pow (B : Two R) (i : Fin 2) (k : ℕ) : ((lin B i)^k).natDegree≤k :=
  natDegree_pow_le.trans ((Nat.mul_le_mul_left k (lin_deg B i)).trans (Nat.mul_one _).le)

theorem row_deg (B : Two R) (i : Ix n) : (row B i).natDegree≤n := by
  refine natDegree_mul_le.trans ((Nat.add_le_add (lin_pow _ _ _) (lin_pow _ _ _)).trans ?_)
  exact (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)).le

theorem hom_pow (B : Two R) (i : Fin 2) (k : ℕ) :
    homogenize ((lin B i)^k) k = (homogenize (lin B i) 1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,homogenize_mul _ _ (lin_pow B i k) (lin_deg B i),ih,pow_succ]

def sub (D : Two R) := MvPolynomial.eval₂Hom (C : R →+* R[X]) (lin D)

theorem sub_lin (B D : Two R) (i : Fin 2) :
    sub D (homogenize (lin B i) 1) = lin (B*D) i := by
  simp only [sub,lin,homogenize_add,homogenize_C_mul,homogenize_X (one_ne_zero),
    Nat.sub_self,pow_zero,mul_one,homogenize_C,pow_one,map_add,map_mul,
    MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem sub_row (B D : Two R) (i : Ix n) :
    sub D (homogenize (row B i) n) = row (B*D) i := by
  have ho : homogenize (row B i) n =
      (homogenize (lin B 0) 1)^i.val*(homogenize (lin B 1) 1)^(n-i.val) := by
    have he := homogenize_mul _ _ (lin_pow B 0 i.val) (lin_pow B 1 (n-i.val))
    rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt),hom_pow,hom_pow] at he
  rw [ho,map_mul,map_pow,map_pow,sub_lin,sub_lin,row]

theorem sub_form (p : R[X]) (hp : p.natDegree ≤ n) (D : Two R) :
    sub D (homogenize p n) =
      ∑ j : Ix n, C (p.coeff j.val)*row D j := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  rw [homogenize_finsetSum,map_sum,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sub,homogenize_C_mul,homogenize_X_pow (Nat.le_of_lt_succ j.isLt),
    map_mul,map_pow,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',row]

theorem ρ_mul (n : ℕ) (B D : Two R) : ρ n (B*D)=ρ n B * ρ n D := by
  ext i j
  simp only [ρ,Matrix.of_apply,Matrix.mul_apply]
  rw [←sub_row,sub_form _ (row_deg B i),finsetSum_coeff]
  simp only [coeff_C_mul]

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.ρ_mul
