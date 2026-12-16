import ArchModel
import SixIntegral

/-! In the real six-point case take the two unscaled cubic roots
r₊³ = (√A+√C)² and r₋³ = (√A-√C)². This derives the normalized cubic
as well as the exact change of the archimedean term. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre
open Real

def cube (x : ℝ) := x^((3:ℝ)⁻¹)
theorem cube_pow {x : ℝ} (hx : 0 ≤ x) : cube x ^ 3 = x := by
  simpa only [Nat.cast_ofNat,cube] using
    (Real.rpow_inv_natCast_pow hx (by decide : (3:ℕ)≠0))
theorem cube_pos {x : ℝ} (hx : 0<x) : 0<cube x := Real.rpow_pos_of_pos hx _
theorem cubert_nonneg {x : ℝ} (hx : 0≤x) : 0≤cube x := Real.rpow_nonneg hx _

def plus6 (A C : ℕ) := cube ((√(A:ℝ)+√(C:ℝ))^2)
def minus6 (A C : ℕ) := cube ((√(A:ℝ)-√(C:ℝ))^2)
def outer6 (A C : ℕ) := log (plus6 A C + minus6 A C)/2 + log 3/4

theorem pair6 {A B C : ℕ} (hp : Primitive A B C) (he : A+B=C ∨ B+C=A) :
    (plus6 A C)^3 + (minus6 A C)^3 = 4*(mx A B C:ℝ)-2*B ∧
    plus6 A C * minus6 A C = (cube B)^2 := by
  have ha : (√(A:ℝ))^2=A := Real.sq_sqrt (by positivity)
  have hc : (√(C:ℝ))^2=C := Real.sq_sqrt (by positivity)
  have hs : (plus6 A C)^3=(√(A:ℝ)+√(C:ℝ))^2 := cube_pow (sq_nonneg _)
  have hd : (minus6 A C)^3=(√(A:ℝ)-√(C:ℝ))^2 := cube_pow (sq_nonneg _)
  constructor
  · rw [hs,hd]
    linear_combination 2*ha+2*hc+2*(perimeter hp)
  · have hsq : ((A:ℝ)-C)^2=(B:ℝ)^2 := by
      rcases he with h|h
      · have h' : (A:ℝ)+B=C := by exact_mod_cast h
        rw [show (A:ℝ)-C= -(B:ℝ) by linarith,neg_sq]
      · have h' : (B:ℝ)+C=A := by exact_mod_cast h
        rw [show (A:ℝ)-C=B by linarith]
    have hprod : (√(A:ℝ)+√(C:ℝ))*(√(A:ℝ)-√(C:ℝ))=(A:ℝ)-C := by
      rw [← sq_sub_sq,ha,hc]
    apply (show Odd 3 by decide).pow_inj.mp
    rw [mul_pow,hs,hd,←mul_pow,hprod,hsq,pow_right_comm,cube_pow (by positivity)]

theorem cubic6 {s t M y B : ℝ} (hm : 0<M) (hc : y^3=B)
    (hs : s^3+t^3=4*M^3-2*B) (hp : s*t=y^2) :
    ((s+t)/M)^3=4-2*(y/M)^3+3*(y/M)^2*((s+t)/M) := by
  field_simp
  linear_combination hs + 2*hc + 3*(s+t)*hp

theorem surface6 {A B C : ℕ} (hp : Primitive A B C) (he : A+B=C ∨ B+C=A) :
    ∃ x z, Local6.Surface A B C x z ∧ outer6 A C = arch6 A B C z := by
  have hm : 0<(mx A B C:ℝ) := by exact_mod_cast mxpos hp
  have ha : 0<(A:ℝ) := by exact_mod_cast hp.1
  have hb : 0<(B:ℝ) := by exact_mod_cast hp.2.1
  have hc : 0<(C:ℝ) := by exact_mod_cast hp.2.2.1
  have hm' := cube_pos hm
  have hb' := cube_pos hb
  have hu : 0<plus6 A C := cube_pos (by positivity)
  have hv : 0≤minus6 A C := cubert_nonneg (sq_nonneg _)
  have hsum := add_pos_of_pos_of_nonneg hu hv
  have hbM : (B:ℝ)≤mx A B C := by exact_mod_cast (show B≤mx A B C by unfold mx;omega)
  have hcube : cube B ≤ cube (mx A B C) := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hm'.le (by decide : (3:ℕ)≠0)
    rw [cube_pow hm.le,cube_pow hb.le] at hh
    exact hbM.not_gt hh
  obtain ⟨hs,hp'⟩ := pair6 hp he
  refine ⟨cube B/cube (mx A B C),(plus6 A C+minus6 A C)/cube (mx A B C),?_,?_⟩
  · refine ⟨(div_pos hb' hm').le,(div_le_one hm').mpr hcube,?_,div_pos hsum hm',?_⟩
    · rw [div_pow,cube_pow hm.le,cube_pow hb.le,div_mul_cancel₀ _ hm.ne']
    · exact cubic6 hm' (cube_pow hb.le) (by rw [cube_pow hm.le,hs]) hp'
  · have hl := congrArg log (cube_pow hm.le)
    rw [log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    unfold outer6 arch6 ht lg
    rw [log_div hsum.ne' hm'.ne']
    linarith only [hl]

end FC.Fibre
#print axioms FC.Fibre.surface6
