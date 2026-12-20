import SieveMask
import FifthJoint

/- Convert all integral-model reductions to allowed directions without
   any hypothesis on x or y separately, including double zero. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace SFC5.Sieve
open Elim
variable {p m : ℕ} [Fact p.Prime] {x y a b d e g u v : ZMod p}

theorem nonzero (hp : 7 ≤ p) :
    (2:ZMod p) ≠ 0 ∧ (3:ZMod p) ≠ 0 ∧ (5:ZMod p) ≠ 0 := by
  have h (n : ℕ) (hn : 0<n) (hlt : n<p) : (n:ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun he => (not_le.mpr hlt) (Nat.le_of_dvd hn he)
  exact ⟨by simpa using h 2 (by decide) (by omega),
    by simpa using h 3 (by decide) (by omega),by simpa using h 5 (by decide) (by omega)⟩

theorem from_plain (hp : 7 ≤ p) (hm : check0 p m=true)
    (hB : 2*a*b + 4*d*g + 2*e^2=0) (hC : 2*a*d + b^2 + 4*e*g=0)
    (hE : 2*a*g + 2*b*e + d^2=0) (hx : d=40*x) (hy : d+5*g=80*y) :
    good m x y := by
  obtain ⟨h2,_,h5⟩ := nonzero hp
  by_cases hd : d=0
  · have h40 : (40:ZMod p) ≠ 0 := by
      rw [show (40:ZMod p)=2^3*5 by ring]
      exact mul_ne_zero (pow_ne_zero _ h2) h5
    have h0 := (mul_eq_zero.mp (hx.symm.trans hd)).resolve_left h40
    by_cases hy : y=0
    · exact Or.inl ⟨h0,hy⟩
    right
    simp only [dir,ite_eq_right hy,h0,zero_mul,ZMod.val_zero]
    exact zero_ok hm
  let w := d⁻¹
  have hw : d*w=1 := mul_inv_cancel₀ hd
  have hf : f0 (g*w) (b*w)=0 := by
    apply Elim.plain (a:=a*w) (e:=e*w)
    · linear_combination w^2*hB-4*g*w*hw
    · linear_combination w^2*hC-2*a*w*hw
    · linear_combination w^2*hE-(d*w+1)*hw
  apply transfer (chart0_ok hm hf) (Or.inl h2)
  linear_combination x*w*hy-2*y*w*hx+(2*y-x)*hw

theorem from_unit (hp : 7 ≤ p) (hm : check1 p m=true)
    (hx : -u+6*v=1440*x) (hy : u+2*v=288*y)
    (ht : ∀ w : ZMod p, ∃ a r e, model a (u*w) (v*w) r e) : good m x y := by
  obtain ⟨h2,h3,h5⟩ := nonzero hp
  have h8 : (8:ZMod p) ≠ 0 := by rw [show (8:ZMod p)=2^3 by ring];exact pow_ne_zero _ h2
  have h9 : (9:ZMod p) ≠ 0 := by rw [show (9:ZMod p)=3^2 by ring];exact pow_ne_zero _ h3
  have hxy : x*(5*(u+2*v))=y*(6*v-u) := by linear_combination 5*x*hy-y*hx
  by_cases hv : v=0
  · by_cases hu : u=0
    · have h288 : (288:ZMod p) ≠ 0 := by
        rw [show (288:ZMod p)=2^5*9 by ring]
        exact mul_ne_zero (pow_ne_zero _ h2) h9
      have h1440 : (1440:ZMod p) ≠ 0 := by
        rw [show (1440:ZMod p)=288*5 by ring]
        exact mul_ne_zero h288 h5
      rw [hu,hv] at hx hy
      exact Or.inl ⟨(mul_eq_zero.mp (hx.symm.trans (by ring))).resolve_left h1440,
        (mul_eq_zero.mp (hy.symm.trans (by ring))).resolve_left h288⟩
    obtain ⟨A,r,E,h⟩ := ht u⁻¹
    rw [mul_inv_cancel₀ hu,hv,zero_mul] at h
    apply transfer (inf_ok hm (infinity h)) (Or.inr h5)
    apply mul_left_cancel₀ hu
    rw [hv] at hxy
    linear_combination hxy
  · obtain ⟨A,r,E,h⟩ := ht v⁻¹
    rw [mul_inv_cancel₀ hv] at h
    apply transfer (chart1_ok hm (finite_chart h h9))
    · by_contra! hn
      apply h8
      have hs := (mul_eq_zero.mp hn.2).resolve_left h5
      linear_combination hn.1+hs
    · have hw := mul_inv_cancel₀ hv
      linear_combination v⁻¹*hxy - (10*x-6*y)*hw

theorem from_loc (hp : 7 ≤ p) {j : Bool} {x y : ℤ}
    (hm : check j p m=true) (hl : Joint.Loc j x y p) :
    good m (x:ZMod p) (y:ZMod p) := by
  obtain ⟨a,b,d,e,g,_,_,_,ht⟩ := hl
  cases j
  · simp only [Bool.false_eq_true,ite_false] at ht
    exact from_plain hp hm ht.2.1 ht.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2.1 ht.2.2.2.2.2.2
  · simp only [ite_true] at ht
    apply from_unit hp hm ht.2.2.2.2.2.1 ht.2.2.2.2.2.2
    intro w
    exact ⟨_,_,_,Elim.scale ht.2.1 ht.2.2.1 ht.2.2.2.2.1 w⟩

end SFC5.Sieve
#print axioms SFC5.Sieve.from_loc
