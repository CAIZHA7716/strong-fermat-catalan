import UniformHeight

set_option autoImplicit false
namespace FC.Uniform
open Factors

theorem split_powers {x t y n : ℕ} (hp : Primitive (x^2) (t^2) (y^n))
    (h : x^2+y^n=t^2 ∨ t^2+y^n=x^2) :
    ∃ g d e u v, Pair n t g d e u v ∧ (x^2+y^n=t^2 → d+e=(3-g)*t) := by
  have cop : (x^2).Coprime (t^2) := hp.2.2.2.1
  rw [Nat.coprime_pow_left_iff (by decide),Nat.coprime_pow_right_iff (by decide)] at cop
  have pos {x : ℕ} (h : 0 < x^2) : 0<x := by
    by_contra! hz
    simp [show x=0 by omega] at h
  exact split_exists (pos hp.1) (pos hp.2.1) hp.2.2.1 cop h

theorem four_all (geo : Geometry) (n : ℕ) (hn : 6≤n) : Excludes 2 4 n := by
  intro x z y hp
  by_cases hs : x^2+z^4=y^n
  · by_cases h6 : n=6
    · subst n
      have h6 : y^6=(y^3)^2 := pow_mul y 3 2
      rw [h6] at hp hs
      obtain ⟨g,d,e,u,v,hp',hh⟩ := split_powers (prim23 hp) (Or.inl hs)
      exact cube_four geo hp' (hh hs)
    · exact four_sum geo (by omega) hp hs
  · have he : x^2+y^n=z^4 ∨ z^4+y^n=x^2 := by
      have := hp.2.2.2.2.2.2
      omega
    rw [show z^4=(z^2)^2 by exact pow_mul z 2 2] at hp he
    obtain ⟨g,d,e,u,v,hp',_⟩ := split_powers hp he
    exact four_difference geo hn hp'

theorem five_six (geo : Geometry) : Excludes 2 5 6 := by
  intro x y z hp
  by_cases he : x^2+z^6=y^5
  · exact gaussian geo hp he
  · have h : x^2+y^5=z^6 ∨ z^6+y^5=x^2 := by have := hp.2.2.2.2.2.2;omega
    rw [show z^6=(z^3)^2 by exact pow_mul z 3 2] at hp h
    obtain ⟨g,d,e,u,v,hp',_⟩ := split_powers (prim23 hp) h
    exact cube_five geo hp'

end FC.Uniform
#print axioms FC.Uniform.four_all
#print axioms FC.Uniform.five_six
