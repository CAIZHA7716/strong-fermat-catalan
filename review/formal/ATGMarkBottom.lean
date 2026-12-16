import ATGMarkJoint

/-! Split the first minimum from the remaining joint image and identify every later value set with the residual square matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Matrix Finset

namespace Joint
variable {E : Type} [Field E] {e : ℕ} {v : Val E}

def bottom (M : Sq (e+1) E) : Sq e E := M.submatrix Fin.succ Fin.succ

variable {M : Sq (e+1) E}
variable (h : ∀ j : Fin e,M 0 j.succ=0) (h₀ : M 0 0≠0)
include h in
theorem bottom_det : M.det=M 0 0*(bottom M).det := by
  rw [det_succ_row_zero,Fin.sum_univ_succ]
  simp [h,bottom,Fin.succAbove_zero]

include h in
theorem head_eval (x : V (e+1) E) : (M *ᵥ x) 0=M 0 0*x 0 := by
  simp [mulVec,dotProduct,Fin.sum_univ_succ,h]

theorem tail_eval {x : V (e+1) E} (hx : x 0=0) (i : Fin e) :
    (M *ᵥ x) i.succ=(bottom M *ᵥ x ∘ Fin.succ) i := by
  rw [mulVec,dotProduct,Fin.sum_univ_succ,hx,mul_zero,zero_add]
  rfl

include h in
theorem head_values {a : ℝ} (ha : Eqv v (M 0 0) a) :
    IsLeast (values v (image v M) 0) a := by
  constructor
  · refine ⟨_,⟨Pi.single 0 1,?_,rfl⟩,fun i hi => ((Fin.zero_le i).not_gt hi).elim,?_⟩
    · intro i
      by_cases hi : i=0 <;> simp [hi,Ge]
    rw [head_eval h,Pi.single_eq_same,mul_one]
    exact ha
  rintro b ⟨_,⟨x,hx,rfl⟩,_,hb⟩
  rw [head_eval h] at hb
  exact WithTop.coe_le_coe.mp ((show (a:WithTop ℝ) ≤ v (M 0 0 * x 0) from (ha.ge.mul (hx 0)).down (le_of_eq (add_zero a).symm)).trans (Eq.le hb))

include h h₀ in
theorem tail_values (i : Fin e) :
    values v (image v M) i.succ=values v (image v (bottom M)) i := by
  ext a
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,hz,ha⟩
    have h0 : x 0=0 := by
      have he := hz 0 (Fin.succ_pos i)
      rw [head_eval h] at he
      exact (mul_eq_zero.mp he).resolve_left h₀
    refine ⟨_,⟨x ∘ Fin.succ,fun j => hx _,rfl⟩,?_,?_⟩
    · intro j hj
      rw [←tail_eval h0]
      exact hz _ (Fin.succ_lt_succ_iff.mpr hj)
    rwa [tail_eval h0] at ha
  rintro ⟨_,⟨x,hx,rfl⟩,hz,ha⟩
  let y : V (e+1) E := Fin.cons 0 x
  have hy : y 0=0 := rfl
  have ht : y ∘ Fin.succ=x := by ext;simp [y]
  refine ⟨_,⟨y,?_,rfl⟩,?_,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => simp [hy,Ge]
    | succ j => simpa [y] using hx j
  · intro j hj
    cases j using Fin.cases with
    | zero => rw [head_eval h,hy,mul_zero]
    | succ j =>
      rw [tail_eval hy,ht]
      exact hz _ (Fin.succ_lt_succ_iff.mp hj)
  rwa [tail_eval hy,ht]

end Joint

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Joint.head_values
#print axioms FC.Fibre.ATG.H.Power.Joint.tail_values
