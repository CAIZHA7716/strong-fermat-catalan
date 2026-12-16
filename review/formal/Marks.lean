import Basis
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
Rationality of the marked point gives a rational trace U+U⁻¹ and
4-(U+U⁻¹)² = 3s². The degree-24 map then reduces to rational-square tests.
-/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace FC.Mark
open scoped ComplexConjugate

def RationalPoint (ζ U : ℂ) := ∃ m n : ℚ, (m≠0 ∨ n≠0) ∧
  (m:ℂ)*(ζ-ζ^2*U)=n*(1-U)

def standard (ζ : ℂ) := ζ^2+ζ+1=0 ∧ conj ζ=ζ^2

theorem trace_of_rational {ζ U : ℂ} (hζ : standard ζ) (hp : RationalPoint ζ U) :
    U≠0 ∧ conj U = U⁻¹ ∧
      ∃ x s : ℚ, (x:ℂ) = U+U⁻¹ ∧ 4-x^2=3*s^2 := by
  obtain ⟨hz,hc⟩ := hζ
  obtain ⟨m,n,hpos,he⟩ := hp
  let a : ℂ := m*ζ-n
  let b : ℂ := m*ζ^2-n
  let d : ℚ := m^2+m*n+n^2
  have hd : 0 < d := by
    unfold d
    rcases hpos with h|h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (m+2*n)]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (2*m+n)]
  have hd' : (d:ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hd.ne'
  have hab : a*b=(d:ℂ) := by
    unfold a b d
    push_cast
    linear_combination ((m:ℂ)^2*(ζ-1)-m*n)*hz
  have hnz : a*b≠0 := hab.symm ▸ hd'
  have ha := left_ne_zero_of_mul hnz
  have hb := right_ne_zero_of_mul hnz
  have hu : U=a/b := by rw [eq_div_iff hb]; unfold a b;linear_combination -he
  have hc1 : conj a=b := by simp [a,b,hc]
  have hc2 : conj b=a := by rw [←hc1]; simp
  have hsum : a+b=-(m:ℂ)-2*n := by unfold a b; linear_combination (m:ℂ)*hz
  have hnum : a^2+b^2=((m:ℂ)+2*n)^2-2*d := by
    rw [←hab]
    linear_combination (a+b-(m:ℂ)-2*n)*hsum
  refine ⟨by rw [hu];exact div_ne_zero ha hb,?_,((m+2*n)^2-2*d)/d,m*(m+2*n)/d,?_,?_⟩
  · rw [hu,map_div₀,hc1,hc2,inv_div]
  · push_cast
    rw [←hnum,hu,inv_div,←hab]
    field_simp
  · field_simp
    unfold d
    ring

theorem trace3 {U : ℂ} {x : ℚ} (hu : U≠0) (hx : (x:ℂ)=U+U⁻¹) :
    ((x^3-3*x:ℚ):ℂ) = U^3+(U^3)⁻¹ := by
  push_cast
  rw [hx]
  field_simp
  ring

theorem trace6 {U : ℂ} {x : ℚ} (hu : U≠0) (hx : (x:ℂ)=U+U⁻¹) :
    (((x^3-3*x)^2:ℚ):ℂ) = U^6+(U^6)⁻¹+2 := by
  rw [Rat.cast_pow,trace3 hu hx]
  field_simp
  ring

theorem no_bad_squares (x s : ℚ) (h : 4-x^2=3*s^2) :
    x^3-3*x ≠ 0 ∧ (x^3-3*x)^2 ≠ 100/27 ∧ (x^3-3*x)^2 ≠ 44/27 := by
  have h1 : ¬ IsSquare (4/3:ℚ) := by decide +kernel
  have h2 : ¬ IsSquare (3:ℚ) := by decide +kernel
  have h3 : ¬ IsSquare (100/27:ℚ) := by decide +kernel
  have h4 : ¬ IsSquare (44/27:ℚ) := by decide +kernel
  constructor
  · intro he
    have hh : x*(x^2-3)=0 := by linarith
    rcases mul_eq_zero.mp hh with hx|hx
    · apply h1
      rw [show (4/3:ℚ)=s^2 by rw [hx] at h;linarith]
      exact IsSquare.sq _
    · apply h2
      rw [show (3:ℚ)=x^2 by linarith]
      exact IsSquare.sq _
  · exact ⟨fun e => h3 (e ▸ IsSquare.sq _),fun e => h4 (e ▸ IsSquare.sq _)⟩

def fiber24 (W j : ℂ) : Prop := (W-1)*(9-W)^3=64*j*W^3

theorem reciprocal {W : ℂ} {j : ℚ} (hw : W≠0) (hw' : conj W=W⁻¹)
    (h : fiber24 W j) :
    (W^2-1)*(27*(W^2+1)-46*W)*(27*(W^2+1)+10*W)=0 := by
  have h' := congrArg (conj : ℂ → ℂ) h
  simp only [map_mul,map_pow,map_sub,map_one,map_ofNat,map_ratCast,hw'] at h'
  have h2 : W^2*(1-W)*(9*W-1)^3=64*(j:ℂ)*W^3 := by
    field_simp at h'
    linear_combination W^2*h'
  rw [←reciprocal_factor,h2,h,sub_self]

theorem nonrat24 {ζ U : ℂ} {j : ℚ} (hζ : standard ζ) (hj : j≠0)
    (hf : fiber24 (U^6) j) : ¬ RationalPoint ζ U := by
  intro hp
  obtain ⟨hu,hc,x,s,hx,hs⟩ := trace_of_rational hζ hp
  have hw : U^6≠0 := pow_ne_zero _ hu
  have hw' : conj (U^6)=(U^6)⁻¹ := by rw [map_pow,hc,inv_pow]
  have hh := reciprocal hw hw' hf
  have ht := trace6 hu hx
  have ht' : (U^6)*(((x^3-3*x)^2:ℚ):ℂ)=(U^6)^2+1+2*U^6 := by
    rw [ht]
    field_simp
  obtain ⟨ne0,ne1,ne2⟩ := no_bad_squares x s hs
  rcases mul_eq_zero.mp hh with hh|hh
  · rcases mul_eq_zero.mp hh with hh|hh
    · have hh' : (U^6-1)*(U^6+1)=0 := by linear_combination hh
      rcases mul_eq_zero.mp hh' with h1|h1
      · have h1' := sub_eq_zero.mp h1
        have h2 : (j:ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hj
        simp [fiber24,h1',h2] at hf
      · have h2 : U^6 = -1 := by linear_combination h1
        rw [h2] at ht
        have h0 : (((x^3-3*x)^2:ℚ):ℂ) = 0 := by rw [ht];norm_num
        exact (pow_ne_zero 2 ne0) (Rat.cast_eq_zero.mp h0)
    · apply ne1
      apply Rat.cast_injective (α:=ℂ)
      rw [Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat]
      apply mul_left_cancel₀ hw
      linear_combination ht' + (1/27)*hh
  · apply ne2
    apply Rat.cast_injective (α:=ℂ)
    rw [Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat]
    apply mul_left_cancel₀ hw
    linear_combination ht' + (1/27)*hh

end FC.Mark
#print axioms FC.Mark.trace_of_rational
#print axioms FC.Mark.nonrat24
