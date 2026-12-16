import CycloFiveExtract

/-! No primitive signed sum of two fifth powers is three times
a nonzero square. This includes both orders of the difference. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FC.CycloFive
variable {a b c : ℕ}

theorem signed (h : Primitive a (b^5) (c^5)) :
    ∃ x y : ℤ, IsCoprime x y ∧ x^5-y^5=(a:ℤ) ∧
      x.natAbs*y.natAbs=b*c := by
  have hg : (b^5).Coprime (c^5) := h.2.2.2.2.2.1
  rw [Nat.coprime_pow_left_iff (by decide),Nat.coprime_pow_right_iff (by decide)] at hg
  rcases h.2.2.2.2.2.2 with he|he|he
  · have h₁ : (a:ℤ)+(b:ℤ)^5=(c:ℤ)^5 := by exact_mod_cast he
    exact ⟨c,b,hg.symm.isCoprime,by linarith only [h₁],by simp [Nat.mul_comm]⟩
  · have h₁ : (a:ℤ)+(c:ℤ)^5=(b:ℤ)^5 := by exact_mod_cast he
    exact ⟨b,c,hg.isCoprime,by linarith only [h₁],rfl⟩
  have h₁ : (b:ℤ)^5+(c:ℤ)^5=(a:ℤ) := by exact_mod_cast he
  exact ⟨b,-(c:ℤ),hg.isCoprime.neg_right,by linarith only [h₁],by simp⟩

theorem three_fifth (h : Primitive (3*a^2) (b^5) (c^5)) : False := by
  obtain ⟨x,y,hg,he,_⟩ := signed h
  have ha : (a:ℤ)≠0 := by
    intro h₀
    have := h.1
    simp [show a=0 by omega] at this
  push_cast at he
  exact no_twist hg ha he

theorem three_tenth (h : Primitive (3*a^2) (b^5) (c^10)) : False := by
  apply three_fifth (a:=a) (b:=b) (c:=c^2)
  rw [←pow_mul]
  exact h

end FC.CycloFive
#print axioms FC.CycloFive.three_fifth
#print axioms FC.CycloFive.three_tenth
