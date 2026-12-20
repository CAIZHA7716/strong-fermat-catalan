import FifthProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- A cyclic square in five coordinates. The correlation identity replaces
   all embeddings, roots of unity and Fourier inversion by one polynomial
   identity and inequalities for the real fifth root of two. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace SFC5

theorem cycle (a b d e g : ℝ) :
    (a^2+b^2+d^2+e^2+g^2)^2 ≤
    (a^2+2*b*g+2*d*e)^2 + (2*a*b+2*d*g+e^2)^2 + (2*a*d+b^2+2*e*g)^2 +
      (2*a*e+2*b*d+g^2)^2 + (2*a*g+2*b*e+d^2)^2 := by
  let P := a*b+b*d+d*e+e*g+g*a
  let Q := a*d+b*e+d*g+e*a+g*b
  calc
    _ ≤ (a^2+b^2+d^2+e^2+g^2)^2 + 2*P^2 + 2*Q^2 := by
      linarith only [sq_nonneg P,sq_nonneg Q]
    _ = _ := by unfold P Q;ring

def low (v : Coeff) : ℤ :=
  60*v.a^2 + 79*v.b^2 + 104*v.d^2 + 137*v.e^2 + 181*v.g^2
def high (v : Coeff) : ℤ :=
  60*v.a^2 + 80*v.b^2 + 105*v.d^2 + 139*v.e^2 + 183*v.g^2
noncomputable def weight (r : ℝ) (v : Coeff) : ℝ :=
  (v.a:ℝ)^2 + (r*v.b)^2 + (r^2*v.d)^2 + (r^3*v.e)^2 + (r^4*v.g)^2

theorem scaled_cycle {r : ℝ} (hr : r^5=2) (v : Coeff) :
    weight r v ^ 2 ≤ weight r v.square := by
  have h := cycle v.a (r*v.b) (r^2*v.d) (r^3*v.e) (r^4*v.g)
  apply le_trans h
  unfold weight Coeff.square
  push_cast
  have h₀ : (v.a:ℝ)^2+2*(r*v.b)*(r^4*v.g)+2*(r^2*v.d)*(r^3*v.e) =
      (v.a:ℝ)^2+4*v.b*v.g+4*v.d*v.e := by
    linear_combination (2*v.b*v.g+2*v.d*v.e)*hr
  have h₁ : 2*(v.a:ℝ)*(r*v.b)+2*(r^2*v.d)*(r^4*v.g)+(r^3*v.e)^2 =
      r*(2*v.a*v.b+4*v.d*v.g+2*(v.e:ℝ)^2) := by
    linear_combination r*(2*v.d*v.g+(v.e:ℝ)^2)*hr
  have h₂ : 2*(v.a:ℝ)*(r^2*v.d)+(r*v.b)^2+2*(r^3*v.e)*(r^4*v.g) =
      r^2*(2*v.a*v.d+(v.b:ℝ)^2+4*v.e*v.g) := by
    linear_combination (2*r^2*v.e*v.g)*hr
  have h₃ : 2*(v.a:ℝ)*(r^3*v.e)+2*(r*v.b)*(r^2*v.d)+(r^4*v.g)^2 =
      r^3*(2*v.a*v.e+2*v.b*v.d+2*(v.g:ℝ)^2) := by
    linear_combination (r^3*(v.g:ℝ)^2)*hr
  rw [h₀,h₁,h₂,h₃]
  exact le_of_eq (by ring)

theorem sandwich {r : ℝ} (hr : 1.148 ≤ r) (hs : r ≤ 1.149) (v : Coeff) :
    (low v:ℝ) ≤ 60*weight r v ∧ 60*weight r v ≤ (high v:ℝ) := by
  have h : 0 ≤ r := by linarith
  have f (m : ℕ) (u : ℤ) : 1.148^m*(u:ℝ)^2 ≤ r^m*(u:ℝ)^2 ∧
      r^m*(u:ℝ)^2 ≤ 1.149^m*(u:ℝ)^2 :=
    ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hr m) (sq_nonneg _),
     mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h hs m) (sq_nonneg _)⟩
  have B := f 2 v.b
  have D := f 4 v.d
  have E := f 6 v.e
  have G := f 8 v.g
  unfold low high weight
  push_cast
  constructor <;> linarith only [B.1,B.2,D.1,D.2,E.1,E.2,G.1,G.2,
    sq_nonneg (v.b:ℝ),sq_nonneg (v.d:ℝ),sq_nonneg (v.e:ℝ),sq_nonneg (v.g:ℝ)]

/-- An integral inequality valid for all five-tuples, with no equation
    or height assumed. -/
theorem energy (v : Coeff) : low v ^ 2 ≤ 60 * high v.square := by
  let r : ℝ := (2:ℝ)^((5:ℕ):ℝ)⁻¹
  have hr : r^5=2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  have ht : 1.148 ≤ r :=
    (show Odd 5 by decide).strictMono_pow.le_iff_le.mp (by rw [hr];norm_num)
  have hu : r ≤ 1.149 :=
    (show Odd 5 by decide).strictMono_pow.le_iff_le.mp (by rw [hr];norm_num)
  have h0 : (0:ℝ) ≤ low v := by unfold low;push_cast;positivity
  have h1 := pow_le_pow_left₀ h0 (sandwich ht hu v).1 2
  have h2 := scaled_cycle hr v
  have h3 := (sandwich ht hu v.square).2
  have he : (low v:ℝ)^2 ≤ 60*(high v.square:ℝ) := by linarith only [h1,h2,h3]
  exact_mod_cast he

end SFC5
#print axioms SFC5.energy
