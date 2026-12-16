import Marks12

/-! Rationality tests for the octic and Gaussian comparisons.
The Gaussian argument needs only that r² is not real. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FC.Mark
open scoped ComplexConjugate
open Complex

def Rational8 (U : ℂ) :=
  ∃ m n : ℚ, (m≠0 ∨ n≠0) ∧ (m:ℂ)*I*(1+U)=n*(1-U)

def Fiber8 (U : ℂ) (B C : ℕ) :=
  (C:ℂ)*(U^4-1)^2 = -(B:ℂ)*(4*U^4)

theorem unit8 {U : ℂ} (hp : Rational8 U) : ‖U‖=1 := by
  obtain ⟨m,n,h,he⟩ := hp
  let a : ℂ := n+m*I
  have hne : a≠0 := by
    intro hz
    have hn := congrArg re hz
    have hm := congrArg im hz
    simp [a] at hm hn
    exact h.elim (fun h => h (by exact_mod_cast hm)) (fun h => h (by exact_mod_cast hn))
  have h1 : U*a=conj a := by
    simp only [a,map_add,map_mul,map_ratCast,conj_I]
    linear_combination he
  have h2 := congrArg norm h1
  rw [norm_mul,norm_conj] at h2
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hne) (h2.trans (one_mul ‖a‖).symm)

theorem nonrat8 {U : ℂ} {B C : ℕ} (h : C<B) (hf : Fiber8 U B C) : ¬Rational8 U := by
  intro hp
  have hu := unit8 hp
  have hs := norm_sub_le (U^4) 1
  rw [norm_pow,hu,one_pow,norm_one] at hs
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have he := congrArg norm hf
  simp only [norm_mul,norm_neg,Complex.norm_natCast,norm_pow,hu,one_pow] at he
  norm_num at he
  have h' : (C:ℝ)<B := by exact_mod_cast h
  linarith only [he,h',mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α:=ℝ) C)]

theorem imag_r {ζ U r : ℂ} (hζ : standard ζ) (he : U^3*(1-r)=1+r)
    (hp : RationalPoint ζ U) : conj r= -r := by
  obtain ⟨hu,hc,_⟩ := trace_of_rational hζ hp
  have hh := congrArg (conj : ℂ → ℂ) he
  simp only [map_mul,map_pow,map_add,map_one,map_sub,hc,inv_pow] at hh
  have hh' := congrArg (fun v : ℂ => U^3*v) hh
  change U^3*((U^3)⁻¹*(1-conj r))=U^3*(1+conj r) at hh'
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 3 hu),one_mul] at hh'
  linear_combination -(1/2)*(1+conj r)*he - (1/2)*(1-r)*hh'

def GaussFiber (x z : ℕ) (r : ℂ) :=
  r^2*((z:ℂ)^3-I*x) = -((z:ℂ)^3+I*x)

theorem nonratG {ζ U r : ℂ} {x z : ℕ} (hx : 0<x) (hz : 0<z) (hζ : standard ζ)
    (hf : GaussFiber x z r) (he : U^3*(1-r)=1+r) : ¬RationalPoint ζ U := by
  intro hp
  have hr := imag_r hζ he hp
  unfold GaussFiber at hf
  have hc := congrArg (conj : ℂ → ℂ) hf
  simp only [map_mul,map_pow,map_natCast,map_sub,map_add,map_neg,conj_I,hr] at hc
  have h : I*(x:ℂ)*(z:ℂ)^3=0 := by
    linear_combination (((z:ℂ)^3+I*x)/4)*hf - (((z:ℂ)^3-I*x)/4)*hc
  exact (mul_ne_zero (mul_ne_zero I_ne_zero (by exact_mod_cast hx.ne'))
    (pow_ne_zero _ (by exact_mod_cast hz.ne'))) h

end FC.Mark
#print axioms FC.Mark.nonrat8
#print axioms FC.Mark.nonratG
