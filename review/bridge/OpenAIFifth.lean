import OpenAIDenseFinal
import MordellDescent

/-! Independent entry for the fifth-power theorem. This proof tree omits
the Beal theorem, all trace computations, and the small signature packages.
The bound in the third alternative is unconditional for every powerful d. -/
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1400000

namespace FCBridge.Dense
open FC FC.Fibre FC.Multiplicity FC.Papers

variable {a b c d n : ℕ}

theorem sixth (hp : Primitive (a^2) (b^3) (c^6)) : a=3 ∧ b=2 ∧ c=1 := by
  rcases orientations (by decide) hp with ⟨y,z,h,hy,hz⟩|⟨_,he⟩
  · have ht := Mordell.plus _ _ _ h
    simp only [basic,List.mem_singleton,Prod.mk.injEq,hy,hz] at ht
    exact ht
  obtain ⟨ha,hb,hc,hg⟩ := bases (by decide) (by decide) (by decide) hp
  exact (List.not_mem_nil (Mordell.minus a b c ha hb hc hg he)).elim

theorem unit (hp : Primitive (a^2) (b^3) 1) : a=3 ∧ b=2 :=
  (sixth (c:=1) (by simpa only [one_pow] using hp)).imp_right And.left

theorem mixed (g : ATG.Geometric) (hp : Primitive (a^2) (b^3) (d^5))
    (hd : Refined.Orders 3 d) : a=3 ∧ b=2 ∧ d=1 := by
  have pos := (bases (by decide) (by decide) (by decide) hp).2.2.1
  by_cases h : d=1
  · subst d
    rw [one_pow] at hp
    exact ⟨(unit hp).1,(unit hp).2,rfl⟩
  exact (full_fifth g (by omega) hd hp).elim

/-- The whole conclusion is about one primitive triple. The three cases
are disjoint, including when one of the other bases is a unit. -/
theorem trichotomy (g : ATG.Geometric) (hp : Primitive (a^2) (b^3) (d^5)) :
    (a=3 ∧ b=2 ∧ d=1) ∨ Thin d ∨
    (Refined.Orders 2 d ∧ (∃ p : ℕ, p.Prime ∧ d.factorization p=2) ∧
      2^288 < max (b^3) (d^5)) := by
  by_cases hf : Refined.Orders 3 d
  · exact Or.inl (mixed g hp hf)
  right
  by_cases ht : Thin d
  · exact Or.inl ht
  have h₂ := thick_of_not_thin ht
  have h₃ : 2≤d := by
    have pos := (bases (by decide) (by decide) (by decide) hp).2.2.1
    by_contra h
    have : d=1 := by omega
    apply hf
    intro q
    simp [this]
  refine Or.inr ⟨h₂,?_,lt_of_not_ge (short hp h₃ h₂)⟩
  by_contra hn
  apply hf
  intro p
  have h := h₂ p
  by_cases he : d.factorization p=2
  · have hm : p∈d.primeFactors := Finsupp.mem_support_iff.mpr (show d.factorization p≠0 by omega)
    exact (hn ⟨p,Nat.prime_of_mem_primeFactors hm,he⟩).elim
  omega

theorem family (g : ATG.Geometric) (hn : 0<n) (hd : 6∣n ∨ (5∣n ∧ 15≤n))
    (hp : Primitive (a^2) (b^3) (c^n)) : a=3 ∧ b=2 ∧ c=1 := by
  have pos := (bases (by decide) (by decide) hn.ne' hp).2.2.1
  by_cases h : c=1
  · subst c
    rw [one_pow] at hp
    exact ⟨(unit hp).1,(unit hp).2,rfl⟩
  have hc : 2≤c := by omega
  exfalso
  rcases hd with ⟨k,hk⟩|⟨⟨k,hk⟩,h'⟩
  · rw [hk,Nat.mul_comm 6 k,pow_mul] at hp
    have := (sixth hp).2.2
    have := hc.trans (Nat.le_self_pow (by omega : k≠0) _)
    omega
  · rw [hk,Nat.mul_comm 5 k] at hp
    exact by_five g (by omega : 3≤k) hc hp

end FCBridge.Dense
#check FCBridge.Dense.mixed
#check FCBridge.Dense.trichotomy
#check FCBridge.Dense.family
#print axioms FCBridge.Dense.sixth
#print axioms FCBridge.Dense.mixed
#print axioms FCBridge.Dense.trichotomy
#print axioms FCBridge.Dense.family
