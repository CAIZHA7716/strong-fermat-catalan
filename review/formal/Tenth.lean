import TenthGauss
import TenthDifference

/-! All three permutations of (2,3,10) reduce to just two types.
The fifth-power test is used only to remove the ramification at 3. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace FC.Tenth
open Fibre
variable {a b c : ℕ}

theorem alternatives (hp : Primitive (a^2) (b^3) (c^10)) :
    (∃ t u q, Split t u q c ∧ b≤t^2+u^2) ∨
    (∃ r s, Primitive (c^5) (2*r^3) (s^3) ∧ b=2*r*s) := by
  by_cases h : a^2+c^10=b^3
  · obtain ⟨t,u,q,hs,hb⟩ := gaussian hp h
    exact .inl ⟨t,u,q,hs,hb.le⟩
  exact difference hp h

theorem prime_three (g : ATG.Principle) (hp : Primitive (a^2) (b^3) (c^10)) : ¬3∣c := by
  rcases alternatives hp with ⟨t,u,q,h,_⟩|⟨r,s,h,_⟩
  · exact h.except g
  exact skew_three h

theorem reduce (g : ATG.Principle) (hp : Primitive (a^2) (b^3) (c^10)) :
    (∃ d e u, c=d*e ∧ Primitive (3*u^2) (e^5) (d^10) ∧ b≤d^10+u^2) ∨
    (∃ r s, Primitive (c^5) (2*r^3) (s^3) ∧ b=2*r*s ∧ ¬3∣c) := by
  rcases alternatives hp with ⟨t,u,q,h,hb⟩|⟨r,s,h,hb⟩
  · obtain ⟨d,e,ht,_,hc,hh⟩ := h.rest (h.except g)
    rw [ht,←pow_mul] at hb
    exact .inl ⟨d,e,u,hc,hh,hb⟩
  exact .inr ⟨r,s,h,hb,skew_three h⟩

end FC.Tenth
#print axioms FC.Tenth.alternatives
#print axioms FC.Tenth.prime_three
#print axioms FC.Tenth.reduce
