import LiteratureSigns
import Edwards

/-! For the descent at exponent 25 we only need the two projected
binary forms from the signed Edwards equation. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace FC.Papers
open Forms

def Edwards : Prop :=
  ∀ (a : ℕ) (Y Z : ℤ), 0<a → Y≠0 → Z≠0 → Y.natAbs.Coprime Z.natAbs →
    (a:ℤ)^2+Y^3+Z^5=0 →
    ∃ G H u v, (G,H)∈models ∧ val u v G=Y ∧ val u v H=Z

theorem Edwards.project (h : Edwards) : EdwardsProjection := by
  intro a b c hp
  obtain ⟨y,z,⟨ha,hy,hz,hg,he⟩,hy',hz'⟩ := odd_sign (by decide) hp
  have hc : y.natAbs.Coprime (-(z^5)).natAbs := by
    rw [Int.natAbs_neg,Int.natAbs_pow]
    exact hg.pow_right _
  have eq : (a:ℤ)^2+y^3+(-(z^5))^5=0 := by
    rw [he];ring
  obtain ⟨G,H,u,v,hm,hG,hH⟩ :=
    h a y (-(z^5)) ha hy (neg_ne_zero.mpr (pow_ne_zero _ hz)) hc eq
  exact ⟨G,H,u,v,hm,by rw [hG,hy'],by rw [hH,Int.natAbs_neg,Int.natAbs_pow,hz']⟩

end FC.Papers
#print axioms FC.Papers.Edwards.project
