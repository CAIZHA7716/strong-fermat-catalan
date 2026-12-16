import OcticJetOrbit

/-! The product over the orbit can be evaluated separately at each
embedding. Inverse labels cancel the linear term log |U|/2. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.Octic
open Jet Gain Mark Real

variable {K : Type} [Field K] [CharZero K] {x z B : ℕ} {U : ℂ}

theorem Input.ltB (h : Input x z B) : z^4<B := by
  have hx := h.hp.1
  rw [←h.he];omega

namespace Root
variable (r : Root K B z) (φ : K →+* ℂ)

def infinity := log (‖φ r.X‖^2+‖φ r.Y‖^2)/2

omit [CharZero K] in
theorem mapped : Fiber8 (φ r.U) B (z^4) := by
  have h := congrArg φ r.hf
  simp only [map_mul,map_pow,map_natCast,map_sub,map_one,map_neg,map_ofNat] at h
  unfold Fiber8
  rw [Nat.cast_pow]
  exact h

omit [CharZero K] in
theorem norm_i : ‖φ r.i‖=1 := by
  have he := congrArg φ r.hi
  rw [map_pow,map_neg,map_one] at he
  have hh := congrArg norm he
  rw [norm_pow,norm_neg,norm_one] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hh)

omit [CharZero K] in
theorem norm_row : ‖φ r.X‖^2+‖φ r.Y‖^2=2*(1+‖φ r.U‖^2) := by
  have h := parallelogram_law_with_norm ℂ (1:ℂ) (φ r.U)
  rw [norm_one] at h
  rw [X,Y,map_mul,norm_mul,r.norm_i φ,one_mul,map_sub,map_add,map_one]
  linarith only [h]

omit [CharZero K] in
theorem infinity_eq (h : Input x z B) (hf : Fiber8 U B (z^4)) :
    r.infinity φ=arch (z^4) U-lg (z^4)/8+log ‖φ r.U‖/2 := by
  have hr := (norm_eq h.hp.2.1 h.ltB (r.mapped φ)).1
  have ha := (arch_eq h.hp.2.1 h.ltB (r.mapped φ)).trans
    (arch_eq h.hp.2.1 h.ltB hf).symm
  have hA := add_right_cancel ha
  rw [←hA,infinity,r.norm_row φ,arch]
  have he : 1+‖φ r.U‖^2=(‖φ r.U‖+‖φ r.U‖⁻¹)*‖φ r.U‖ := by
    rw [add_mul,inv_mul_cancel₀ hr.ne'];ring
  rw [he,Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) hr.ne']
  ring

theorem infinity_sum (h : Input x z B) (hf : Fiber8 U B (z^4)) :
    (∑ i, (r.mark h.hz i).infinity φ)=
      (Fintype.card (PairIdx 4):ℝ)*(arch (z^4) U-lg (z^4)/8) := by
  apply r.orbit_sum h.hz (fun p => p.infinity φ)
  · intro p
    rw [p.neg.infinity_eq φ h hf,p.infinity_eq φ h hf]
    simp [neg]
  · intro p
    rw [p.rot.infinity_eq φ h hf,p.infinity_eq φ h hf]
    dsimp only [rot]
    rw [map_mul,norm_mul,p.norm_i φ,one_mul]
  · rw [r.infinity_eq φ h hf,(r.inv h.hz).infinity_eq φ h hf]
    dsimp only [inv]
    rw [map_inv₀,norm_inv,Real.log_inv]
    ring

end Root
end FC.Fibre.Octic
#print axioms FC.Fibre.Octic.Root.infinity_sum
