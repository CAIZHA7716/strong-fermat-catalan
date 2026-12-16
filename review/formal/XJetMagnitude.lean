import XJetOrbit
import GaussianBridgeModel

/-! Pair the four fourth roots by a quarter turn. The two values of
the normalized mixed term are unordered, even if the places are fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Fibre.X
open Real

variable {K : Type} [Field K] {n A B C : ℕ}

def mag (A B C x : ℕ) := (x:ℝ)/(mx A B C:ℝ)
def lin (A B C : ℕ) := 2*(√(mag A B C B)+√(mag A B C C))
def plusX (a b c : ℝ) := b+c+√((b+c)^2-a^2)
def minusX (a b c : ℝ) := b+c-√((b+c)^2-a^2)

theorem mag_pos (h : Input n A B C) : 0<mag A B C C := by
  unfold mag
  exact div_pos (by exact_mod_cast h.positive.2.2) (by exact_mod_cast mxpos h.hp)

theorem lin_pos (h : Input n A B C) : 0<lin A B C := by
  have hc := mag_pos h
  unfold lin
  positivity

theorem signed_norm {x : K} {D : ℕ} (φ : K →+* ℂ) (h : Signed ((C:K)*x) (D:K)) :
    mag A B C C*‖φ x‖=mag A B C D := by
  have he : (C:ℝ)*‖φ x‖=D := by
    rcases h with e|e <;> simpa only [map_mul,map_neg,map_natCast,norm_mul,norm_neg,
      Complex.norm_natCast] using (congrArg (fun z => ‖φ z‖) e)
  unfold mag
  rw [div_mul_eq_mul_div,he]

theorem paired {x y a b c : ℝ} (hs : x+y=2*(b+c)) (hm : x*y=a^2) :
    (x=plusX a b c ∧ y=minusX a b c) ∨ (x=minusX a b c ∧ y=plusX a b c) := by
  have hh : (b+c)^2-a^2=(x-(b+c))^2 := by
    linear_combination -x*hs+hm
  unfold plusX minusX
  rw [hh,Real.sqrt_sq_eq_abs]
  rcases le_total 0 (x-(b+c)) with hx|hx
  · rw [abs_of_nonneg hx];left;constructor <;> linarith
  · rw [abs_of_nonpos hx];right;constructor <;> linarith

namespace Param
variable (p : Param K A B C) (φ : K →+* ℂ)

def mixed := mag A B C C*‖1-(φ p.t)^2‖^2
def rotated := mag A B C C*‖1+(φ p.t)^2‖^2

theorem abs_i : ‖φ p.i‖=1 := by
  have he := congrArg φ p.hi
  rw [map_pow,map_neg,map_one] at he
  have hh := congrArg norm he
  rw [norm_pow,norm_neg,norm_one] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hh)

theorem abs_t : mag A B C C*‖φ p.t‖^4=mag A B C B := by
  simpa only [map_pow,norm_pow] using (signed_norm (A:=A) (B:=B) φ p.ht)

theorem abs_a : mag A B C C*‖1-(φ p.t)^4‖=mag A B C A := by
  simpa only [map_sub,map_one,map_pow] using (signed_norm (A:=A) (B:=B) φ p.ha)

theorem abs_root : √(mag A B C C)*‖φ p.t‖^2=√(mag A B C B) := by
  rw [←p.abs_t φ,Real.sqrt_mul (by unfold mag;positivity),
    show ‖φ p.t‖^4=(‖φ p.t‖^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]

theorem values :
    let a := mag A B C A
    let b := mag A B C B
    let c := mag A B C C
    (p.mixed φ=plusX a b c ∧ p.rotated φ=minusX a b c) ∨
    (p.mixed φ=minusX a b c ∧ p.rotated φ=plusX a b c) := by
  unfold mixed rotated
  apply paired
  · have hh := parallelogram_law_with_norm ℂ (1:ℂ) ((φ p.t)^2)
    rw [norm_one,norm_pow] at hh
    linear_combination (mag A B C C)*hh + 2*p.abs_t φ
  · rw [←p.abs_a φ,show 1-(φ p.t)^4=(1-(φ p.t)^2)*(1+(φ p.t)^2) by ring,norm_mul]
    ring

theorem mixed_branch (a b : Bool) :
    (p.branch a b).mixed φ = if a then p.rotated φ else p.mixed φ := by
  have hh : (phase a b p.i)^2=if a then -1 else 1 := by
    cases a <;> cases b <;> norm_num [phase,turn,Jet.eps,p.hi]
  unfold mixed rotated
  dsimp only [branch]
  rw [← map_pow,mul_pow,hh]
  cases a <;> simp

end Param
end FC.Fibre.X
#print axioms FC.Fibre.X.Param.values
