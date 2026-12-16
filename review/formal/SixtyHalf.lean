import SixtyC
import TenthSkew

/-! For the entire side with the tenth power at least as large as the
cube we reach the existing Edwards bound. The result holds with either
sign on the cube, without using either small-exponent classification. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 1024
noncomputable section
namespace FC.Thirteen.Dual.Sixty
open Fibre Refined Real
variable {n a b c N : ℕ}

theorem tame_power (hn : 10≤n) (h₂ : ¬2∣c) (h₃ : ¬3∣c) : Deep (c^n) := by
  intro q
  by_cases hd : q∣c
  · rcases order_ge hn c q with h|h
    · exact .inl h
    exact .inr ⟨by rintro rfl;contradiction,by rintro rfl;contradiction,h⟩
  left
  rw [Nat.factorization_pow,Finsupp.smul_apply,Nat.factorization_eq_zero_of_not_dvd hd,smul_zero]

theorem at_least (deep : Deep N) (g : ATG.Geometric)
    (hp : Primitive (a^2) (b^3) N) (he : b^3 ≤ N) : Box 288 (a^2) (b^3) N := by
  rcases c_estimate deep g hp with ⟨hk,_⟩|hu
  · have := hp.1;omega
  have hm : mx (a^2) (b^3) N≤2*N := by
    have := hp.2.2.2.2.2.2
    unfold mx;omega
  have h := half_log hp hm
  apply ht_bound hp
  unfold upper at hu
  push_cast
  linarith only [h,hu,Real.log_two_gt_d9]

theorem tenth (g : ATG.Geometric) (hp : Primitive (a^2) (b^3) (c^10))
    (he : b^3 ≤ c^10) : max (b^3) (c^10)<2^288 := by
  obtain ⟨_,_,h₂,h₃⟩ := Tenth.parity g.read hp
  have hk := at_least (tame_power le_rfl h₂ h₃) g hp he
  unfold Box mx at hk;omega

theorem restrictions (g : ATG.Geometric) (hp : Primitive (a^2) (b^3) (c^10))
    (big : 2^288 < max (b^3) (c^10)) :
    (2∣b ∧ ¬2∣a ∧ ¬2∣c ∧ ¬3∣c) ∧
    (c^10 < b^3 ∧ b^3+c^10=a^2) := by
  refine ⟨Tenth.parity g.read hp,?_⟩
  have he : c^10 < b^3 := lt_of_not_ge (fun h => (tenth g hp h).not_ge big.le)
  have := hp.2.2.2.2.2.2
  have := Tenth.reverse g.read hp
  omega

end FC.Thirteen.Dual.Sixty
#print axioms FC.Thirteen.Dual.Sixty.at_least
#print axioms FC.Thirteen.Dual.Sixty.tenth
#print axioms FC.Thirteen.Dual.Sixty.restrictions
