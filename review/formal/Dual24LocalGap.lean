import Dual24LocalContact
import DyadicHigh
import DyadicLowEnd
import ZeroChart

/-! At a deep contact W ≈ 1 choose T or −T before opening the cube.
Replacing T by −T replaces U by its inverse. The statements retain
the order of the integral chart, to allow a direct height computation. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Dual24Local
open Jet
variable {K E : Type} [Field K] [Field E]
    {v : Val K} {j : Lift v E} {T U : K} {a b d e h : ℝ}

theorem fraction (hX : U^3*(T+1)=T-1) (hn : T+1≠0) :
    U^3=(T-1)/(T+1) := (eq_div_iff hn).mpr hX

theorem inverted (hX : U^3*(T+1)=T-1) (hn : T^2-1≠0) :
    U≠0 ∧ (U⁻¹)^3*(-T+1)= -T-1 := by
  have hu : U≠0 := by
    intro hz
    have h : T=1 := sub_eq_zero.mp (by rw [← hX,hz];norm_num)
    rw [h] at hn
    norm_num at hn
  refine ⟨hu,?_⟩
  field_simp
  linear_combination hX

theorem cubic_ratio (hX : U^3*(T+1)=T-1) (hv : Eqv v (T-1) d) (hw : Eqv v (T+1) e)
    (hv' : Log j (T-1) h) (hw' : Log j (T+1) h) (hh : h≤0) (h₃ : Eqv v 3 b) :
    Eqv v U ((d-e)/3) ∧ Log j U (h-b) := by
  have hx := hv.div hw
  have hl := hv'.div hw' hv.ne hw.ne hh
  rw [← fraction hX hw.ne] at hx hl
  have hu : Eqv v U ((d-e)/3) := by simpa using hx.root (by decide)
  exact ⟨hu,hl.root hu.ne (by simpa using h₃) hh⟩

theorem cubic_gap (hX : U^3*(T+1)=T-1) (hv : Eqv v (T-1) (d-a))
    (hw : Eqv v (T^2-1) d) (hl : Log j (T^2-1) (-1))
    (hv' : Log j (T-1) (-1)) (h₃ : Eqv v 3 b) :
    Eqv v U ((d-2*a)/3) ∧ Log j U (-1-b) := by
  rw [show T^2-1=(T-1)*(T+1) by ring] at hw hl
  have hn := right_ne_zero_of_mul hw.ne
  obtain ⟨e,he⟩ := finite v hn
  have he' : Eqv v (T+1) a := he.shift (by linarith only [(hv.mul he).unique hw])
  have hs := hl.cancel hv' hv.ne hn (by norm_num)
  have h := cubic_ratio hX hv he' hv' hs (by norm_num) h₃
  rw [show d-a-a=d-2*a by ring] at h
  exact h

variable [CharZero K]

theorem deep_cubic (s : Scale v a b) (r : RationalLaw j)
    (hX : U^3*(T+1)=T-1) (hw : Eqv v (T^2-1) d) (hd : 2*a<d)
    (hl : Log j (T^2-1) (-1)) :
    (Eqv v U ((d-2*a)/3) ∧ Log j U (-1-b)) ∨
    (Eqv v U⁻¹ ((d-2*a)/3) ∧ Log j U⁻¹ (-1-b)) := by
  rcases gap_sign s r hw hd hl with ⟨h,h'⟩|⟨h,h'⟩
  · exact Or.inl (cubic_gap hX h hw hl h' s.three)
  have he := (inverted hX hw.ne).2
  exact Or.inr (cubic_gap he h (by rw [neg_sq];exact hw)
    (by rw [neg_sq];exact hl) h' s.three)

end FC.Dual24Local
#print axioms FC.Dual24Local.deep_cubic
