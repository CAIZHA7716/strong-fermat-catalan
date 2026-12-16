import HeightSum24
import ModelBridge
import RowHeight

/-! The quadratic in the sixth power is reciprocal. The height sum
uses only the reciprocal pairing, independently of any local order
of the marked points and without choosing complex square roots. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Fibre.Infinity12
open Real Jet Mark
variable {K : Type} [Field K] {x y b : K}

def root (b x : K) := (x^6-1)^2=4*b*x^6

theorem root_ne (h : root b x) : x≠0 := by
  rintro rfl
  norm_num [root] at h

theorem root_inv (h : root b x) (eq : (x*y)^6=1) : root b y := by
  rw [mul_pow] at eq
  unfold root at h ⊢
  linear_combination y^12*h - (x^6*y^6+1-2*y^6-4*b*y^6)*eq

theorem root_compare (hx : root b x) (hy : root b y) :
    x^6=y^6 ∨ (x*y)^6=1 := by
  rw [mul_pow,← sub_eq_zero,← sub_eq_zero (a:=x^6*y^6),← mul_eq_zero]
  unfold root at hx hy
  linear_combination y^6*hx - x^6*hy

theorem norm_one6 {t : ℂ} (ht : t^6=1) : ‖t‖=1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 6≠0)).mp
  rw [← norm_pow,ht,norm_one,one_pow]

theorem norm_symm {U V j : ℂ} (hu : fiber12 U j) (hv : fiber12 V j) :
    ‖V‖+‖V‖⁻¹=‖U‖+‖U‖⁻¹ := by
  rcases root_compare hv hu with he|he
  · have hs := congrArg norm he
    rw [norm_pow,norm_pow] at hs
    rw [(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 6≠0)).mp hs]
  have hs := norm_one6 he
  rw [norm_mul] at hs
  rw [eq_inv_of_mul_eq_one_left hs,inv_inv,add_comm]

variable {j : ℚ} {X : PairIdx 6 → K}

structure Orbit (j : ℚ) (X : PairIdx 6 → K) : Prop where
  eqn : ∀ i, root (j:K) (X i)
  pair : ∀ i : Fin 6, (X (false,i)*X (true,i))^6=1

theorem orbit_of (h : ∀ i, root (j:K) (X (false,i)))
    (he : ∀ i, (X (false,i)*X (true,i))^6=1) : Orbit j X := by
  refine ⟨?_,he⟩
  rintro ⟨_|_,i⟩
  · exact h i
  · exact root_inv (h i) (he i)

theorem orbit_neg_inv (h : ∀ i, root (j:K) (X (false,i)))
    (he : ∀ i, X (true,i)= -(X (false,i))⁻¹) : Orbit j X := by
  apply orbit_of h
  intro i
  rw [he,mul_neg,mul_inv_cancel₀ (root_ne (h i))]
  norm_num

theorem Orbit.image [CharZero K] (o : Orbit j X) (φ : K →+* ℂ) (i : PairIdx 6) :
    fiber12 (φ (X i)) j := by
  have h := o.eqn i
  unfold root at h
  simpa only [fiber12,map_pow,map_sub,map_one,map_mul,map_ofNat,map_ratCast]
    using congrArg φ h

theorem Orbit.logs (o : Orbit j X) (φ : K →+* ℂ) (i : Fin 6) :
    log ‖φ (X (false,i))‖+log ‖φ (X (true,i))‖=0 := by
  have hp := congrArg φ (o.pair i)
  rw [map_pow,map_mul,map_one] at hp
  have hm := norm_one6 hp
  have hne (r : Bool) : ‖φ (X (r,i))‖≠0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr (root_ne (o.eqn _)))
  rw [← log_mul (hne false) (hne true),← norm_mul,hm,log_one]

end FC.Fibre.Infinity12
#print axioms FC.Fibre.Infinity12.orbit_neg_inv
#print axioms FC.Fibre.Infinity12.norm_symm
#print axioms FC.Fibre.Infinity12.Orbit.logs
