import Tenth
import CycloFive

/-! Eliminate the entire split branch. ATG plus a bounded check are
needed only for 3 ∣ c. The unramified fifth-power twist is excluded
by the elementary descent in CycloFive. -/
set_option autoImplicit false
namespace FC.Tenth
open Fibre
variable {a b c t u q : ℕ}

theorem Split.forces (h : Split t u q c) : 3∣c := by
  by_contra hc
  obtain ⟨_,_,_,_,_,hp⟩ := h.rest hc
  exact CycloFive.three_tenth hp

theorem Split.impossible (h : Split t u q c) (g : ATG.Principle) : False :=
  h.except g h.forces

theorem reverse (g : ATG.Principle) (hp : Primitive (a^2) (b^3) (c^10)) :
    a^2+c^10≠b^3 := by
  intro he
  obtain ⟨_,_,_,h,_⟩ := gaussian hp he
  exact h.impossible g

theorem skew (g : ATG.Principle) (hp : Primitive (a^2) (b^3) (c^10)) :
    ∃ r s, Primitive (c^5) (2*r^3) (s^3) ∧ b=2*r*s ∧ ¬3∣c := by
  rcases reduce g hp with ⟨_,_,_,_,h,_⟩|h
  · exact (CycloFive.three_tenth h).elim
  exact h

theorem parity (g : ATG.Principle) (hp : Primitive (a^2) (b^3) (c^10)) :
    2∣b ∧ ¬2∣a ∧ ¬2∣c ∧ ¬3∣c := by
  obtain ⟨r,s,_,hb,hc⟩ := skew g hp
  have hd : 2∣b := ⟨r*s,by rw [hb,mul_assoc]⟩
  have he : 2∣b^3 := hd.trans (dvd_pow_self _ (by decide))
  refine ⟨hd,?_,?_,hc⟩
  · intro ha
    have ht := Nat.dvd_gcd (ha.trans (dvd_pow_self a (show 2≠0 by decide))) he
    rw [hp.2.2.2.1] at ht;omega
  intro hf
  have ht := Nat.dvd_gcd he (hf.trans (dvd_pow_self c (show 10≠0 by decide)))
  rw [hp.2.2.2.2.2.1] at ht;omega

end FC.Tenth
#print axioms FC.Tenth.Split.forces
#print axioms FC.Tenth.reverse
#print axioms FC.Tenth.skew
#print axioms FC.Tenth.parity
