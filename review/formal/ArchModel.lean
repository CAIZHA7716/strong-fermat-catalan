import TwelveIntegral
import Mathlib.Tactic.LinearCombination

/-! Derive the auxiliary cubic for the twelve-point cover from the
complex equation, for every ordering of the three positive summands. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre
open Real Mark

theorem perimeter {A B C : ℕ} (hp : Primitive A B C) :
    (A:ℝ)+B+C=2*mx A B C := by
  have he := hp.2.2.2.2.2.2
  exact_mod_cast (show A+B+C=2*mx A B C by unfold mx;omega)

def Model12 (A B C : ℕ) (U j : ℂ) :=
  fiber12 U j ∧ ‖j‖ * (C:ℝ) = B ∧ ‖j+1‖ * (C:ℝ) = A

def outer12 (C : ℕ) (U : ℂ) :=
  lg C / 12 + log (‖U‖ + ‖U‖⁻¹)/2 + log 3/4

theorem norm12 {A B C : ℕ} {U j : ℂ} (hp : Primitive A B C)
    (h : Model12 A B C U j) :
    0<‖U‖ ∧ (C:ℝ)*(‖U‖^6+1)^2=4*mx A B C*‖U‖^6 := by
  obtain ⟨hf,hb,ha⟩ := h
  unfold fiber12 at hf
  have hu : U ≠ 0 := by intro he;rw [he] at hf;norm_num at hf
  have hg : (U^6+1)^2=4*(j+1)*U^6 := by linear_combination hf
  have hm := congrArg (fun z : ℂ => ‖z‖) hf
  have hn := congrArg (fun z : ℂ => ‖z‖) hg
  have ht := parallelogram_law_with_norm ℂ (U^6) 1
  simp only [norm_pow,norm_mul,Complex.norm_ofNat,norm_one] at hm hn ht
  rw [hm,hn] at ht
  refine ⟨norm_pos_iff.mpr hu,?_⟩
  linear_combination -(C:ℝ)/2*ht + 2*‖U‖^6*ha + 2*‖U‖^6*hb +
    2*‖U‖^6*(perimeter hp)

theorem radius12 {r t : ℝ} (hr : 0<r) (ht : 0<t)
    (he : t^6*(r^6+1)^2=4*r^6) :
    Surface (t^6) (t*(r+r⁻¹)) := by
  have hz : t^3*(r^6+1)=2*r^3 := by
    have h : (t^3*(r^6+1))^2 = (2*r^3)^2 := by linear_combination he
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp h
  have hcube : (t*(r+r⁻¹))^3 = 3*t^2*(t*(r+r⁻¹))+2 := by
    field_simp
    linear_combination hz
  have hpos : 0<t*(r+r⁻¹) := by positivity
  refine ⟨by positivity,?_,t^2,by positivity,by ring,hcube⟩
  by_contra! hle
  have h1 := pow_le_pow_left₀ hpos.le hle 3
  have h2 : 0<3*t^2*(t*(r+r⁻¹)) := by positivity
  linarith only [hcube,h1,h2]

theorem surface12 {A B C : ℕ} {U j : ℂ} (hp : Primitive A B C)
    (h : Model12 A B C U j) :
    ∃ z, Surface (τ A B C) z ∧ outer12 C U = PQ.arch A B C z := by
  obtain ⟨hr,he⟩ := norm12 hp h
  have hm : 0 < (mx A B C : ℝ) := by exact_mod_cast mxpos hp
  have hc : 0 < (C:ℝ) := by exact_mod_cast hp.2.2.1
  have htau : 0<τ A B C := div_pos hc hm
  let t := (τ A B C)^((6:ℝ)⁻¹)
  have ht : 0<t := Real.rpow_pos_of_pos htau _
  have ht6 : t^6=τ A B C := by
    simpa only [Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow htau.le (by decide : (6:ℕ)≠0))
  have h1 : t^6*(‖U‖^6+1)^2=4*‖U‖^6 := by
    rw [ht6,τ,div_mul_eq_mul_div,div_eq_iff hm.ne']
    linear_combination he
  refine ⟨t*(‖U‖+‖U‖⁻¹),ht6 ▸ radius12 hr ht h1,?_⟩
  have hl := congrArg log ht6
  rw [log_pow,τ,log_div hc.ne' hm.ne'] at hl
  norm_num only [Nat.cast_ofNat] at hl
  unfold outer12 PQ.arch FC.ht lg
  rw [log_mul ht.ne' (by positivity)]
  linarith only [hl]

end FC.Fibre
#print axioms FC.Fibre.surface12
