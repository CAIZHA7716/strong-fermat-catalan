import ATGMarkJoint

/-! Clear the first row by a determinant-one integral shear using a pivot of smallest valuation. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Matrix Finset

namespace Joint
variable {E : Type} [Field E] {e : ℕ} {v : Val E}

def shear (c : V (e+1) E) : Sq (e+1) E :=
  1 + Matrix.of fun i j => if i=0 then c j else 0

theorem right (M : Sq (e+1) E) (c : V (e+1) E) (i j : Fin (e+1)) :
    (M*shear c) i j=M i j+M i 0*c j := by
  rw [shear,mul_add,Matrix.mul_one,Matrix.add_apply,Matrix.mul_apply]
  simp [mul_ite]

theorem shear_det (c : V (e+1) E) (hc : c 0=0) : (shear c).det=1 := by
  have h : (shear c).IsUpperTriangular := by
    intro i j hij
    change j< i at hij
    have hn : i≠0 := ((Fin.zero_le j).trans_lt hij).ne'
    simp [shear,hij.ne',hn]
  rw [det_of_isUpperTriangular h]
  apply prod_eq_one
  intro i _
  by_cases hi : i=0 <;> simp [shear,hi,hc]

theorem shear_inv (c : V (e+1) E) (hc : c 0=0) : shear c*shear (-c)=1 := by
  ext i j
  rw [right]
  by_cases hi : i=0 <;> simp [shear,Matrix.one_apply,hi,hc]

theorem shear_whole {c x : V (e+1) E} (hc : whole v c) (hx : whole v x) :
    whole v (shear c *ᵥ x) := by
  intro i
  unfold mulVec dotProduct Ge
  apply v.map_le_sum
  intro j _
  have hij : Ge v (shear c i j) 0 := by
    rw [shear,Matrix.add_apply,Matrix.one_apply,Matrix.of_apply]
    apply Ge.add
    · split <;> simp [Ge]
    split
    · exact hc j
    simp [Ge]
  exact (hij.mul (hx j)).down (by simp)

theorem shear_image (M : Sq (e+1) E) {c : V (e+1) E} (hc : c 0=0) (hi : whole v c) :
    image v (M*shear c)=image v M := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,shear_whole hi hx,mulVec_mulVec _ _ _⟩
  rintro ⟨x,hx,rfl⟩
  have hn : whole v (-c) := by
    intro i
    rw [Pi.neg_apply,Ge,v.map_neg]
    exact hi i
  exact ⟨_,shear_whole hn hx,by rw [mulVec_mulVec,mul_assoc,shear_inv _ hc,Matrix.mul_one]⟩

theorem zeroRow (M : Sq (e+1) E) (h₀ : M 0 0≠0) (hi : ∀ j,v (M 0 0)≤v (M 0 j)) :
    ∃ L : Sq (e+1) E, image v L=image v M ∧ L.det=M.det ∧ L 0 0≠0 ∧
      ∀ j : Fin e,L 0 j.succ=0 := by
  let c : V (e+1) E := fun j => if j=0 then 0 else -(M 0 j/M 0 0)
  have hc : c 0=0 := by simp [c]
  have hw : whole v c := by
    obtain ⟨a,ha⟩ := Jet.finite v h₀
    intro j
    by_cases hj : j=0
    · simp [hj,hc,Ge]
    have hj' : Ge v (M 0 j) a := (Eq.le (Eq.symm ha)).trans (hi j)
    rw [show c j= -(M 0 j/M 0 0) by simp [c,hj],Ge,v.map_neg,div_eq_mul_inv]
    exact (hj'.mul ha.inv.ge).down (by simp)
  refine ⟨M*shear c,shear_image M hc hw,?_,?_,?_⟩
  · rw [det_mul,shear_det c hc,mul_one]
  · simpa only [right,hc,mul_zero,add_zero] using h₀
  intro j
  rw [right,show c j.succ= -(M 0 j.succ/M 0 0) by simp [c]]
  field_simp
  ring

end Joint

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Joint.zeroRow
