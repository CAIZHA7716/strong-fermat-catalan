import HeightInfinity24
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! An explicit determinant-one matrix for the archimedean metric
and its action on complex rows in the genuine Euclidean norm. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace FC.Fibre.Infinity24
open Matrix Real

def den := sqrt (2*sqrt 3)
theorem den_pos : 0<den := by unfold den; positivity
theorem den_sq : den^2=2*sqrt 3 := sq_sqrt (by positivity)

def mat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2/den, 0; 1/den, sqrt 3/den]

theorem mat_det : mat.det=1 := by
  rw [mat,det_fin_two_of,zero_mul,sub_zero,div_mul_div_comm,← pow_two,den_sq]
  exact div_self (by positivity)

def L : Matrix.SpecialLinearGroup (Fin 2) ℝ := ⟨mat,mat_det⟩

def applied (X Y : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (![X,Y] ᵥ* L.val.map Complex.ofReal)

theorem applied_zero (X Y : ℂ) : (applied X Y) 0=(2*X+Y)/(den:ℂ) := by
  simp [applied,L,mat,vecMul_apply,dotProduct,Fin.sum_univ_two]
  ring

theorem applied_one (X Y : ℂ) : (applied X Y) 1=Y*(sqrt 3:ℝ)/(den:ℂ) := by
  simp [applied,L,mat,vecMul_apply,dotProduct,Fin.sum_univ_two]
  ring

theorem applied_norm (X Y : ℂ) : ‖applied X Y‖^2=rowSq X Y := by
  have hp := parallelogram_law_with_norm ℂ (X+Y) X
  rw [show X+Y+X=2*X+Y by ring,show X+Y-X=Y by ring] at hp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  change ‖(applied X Y) 0‖^2+‖(applied X Y) 1‖^2=_
  rw [applied_zero,applied_one,norm_div,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg den_pos.le,Real.norm_of_nonneg (sqrt_nonneg 3),
    div_pow,div_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤3),den_sq,← add_div,rowSq,
    show (‖X‖^2+‖Y‖^2+‖X+Y‖^2)/sqrt 3 =
      (2*(‖X‖^2+‖Y‖^2+‖X+Y‖^2))/(2*sqrt 3) from
        (mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)).symm]
  congr 1
  linarith only [hp]

theorem log_applied (X Y : ℂ) : log ‖applied X Y‖=log (rowSq X Y)/2 := by
  rw [← applied_norm,Real.log_pow]
  norm_num

theorem atEmb_eq {K : Type} [Field K] (φ : K →+* ℂ) (z w U : K) :
    atEmb φ z w U = log ‖applied (φ (1-U)) (φ (z-w*U))‖ :=
  (log_applied _ _).symm

end FC.Fibre.Infinity24
#print axioms FC.Fibre.Infinity24.mat_det
#print axioms FC.Fibre.Infinity24.applied_norm
#print axioms FC.Fibre.Infinity24.atEmb_eq
