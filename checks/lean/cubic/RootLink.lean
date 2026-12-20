import RootPowers
import Representative

namespace SFC3.Root
variable {a b d N T h k I J R m : ℤ}

theorem Split.distinct_abs (z : Split b N T h k I J R) : |I| ≠ |J| := by
  intro e
  have hs : I^2 = J^2 := by rw [← sq_abs I,e,sq_abs]
  have hm : (I-J)*(I+J) = 0 := by linear_combination hs
  have he := (mul_eq_zero.mp hm).resolve_left z.nz.2.2.2.2
  have hj : J = -I := by omega
  have hv : v 2 J = v 2 I := by simp [hj,v,padicValInt]
  have hc := order_coprime z.cop (by decide : 1 < 2)
  have hw := z.at_two.2.2
  have hu : v 2 (I-J) = 1+v 2 I := by
    rw [show I-J = 2*I by omega,order_mul (by decide) z.nz.2.1,
      show v 2 2 = 1 from padicValInt.self (by decide : 1 < 2)]
  omega

theorem Split.ordered (z : Split b N T h k I J R) :
    ∃ U V : ℤ, ((U = I ∧ V = -J) ∨ (U = -J ∧ V = I)) ∧
      |V| < |U| ∧ 0 < U+V ∧ h*(U+V) = 3*R^2 := by
  have hp : 0 < 3*R^2 := mul_pos (by decide) (sq_pos_of_ne_zero z.nz.2.2.2.1)
  have hd := z.difference
  have hw : 0 < I-J := by
    rcases z.cases_h with e|e <;> rw [e] at hd <;> omega
  rcases lt_or_gt_of_ne z.distinct_abs with hl|hl
  · exact ⟨-J,I,Or.inr ⟨rfl,rfl⟩,by rwa [abs_neg],by omega,by rw [show -J+I = I-J by ring,hd]⟩
  · exact ⟨I,-J,Or.inl ⟨rfl,rfl⟩,by rwa [abs_neg],by omega,by rw [← sub_eq_add_neg,hd]⟩

/-- The gcd assumption can equally be stated in terms of b and N. -/
theorem cop_of_right (eq : a^2+b^3 = N) (hc : Int.gcd b N = 1) : Int.gcd a b = 1 := by
  obtain ⟨u,w,e⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hc
  apply Int.isCoprime_iff_gcd_eq_one.mp
  refine ⟨w*a,u+w*b^2,?_⟩
  linear_combination e + w*eq

theorem from_representative {G : Cubic ℤ} (g : Representative a b d m G)
    (hz : G.A = 0) (ha : a ≠ 0) (hn : N ≠ 0)
    (eq : a^2+b^3 = N) (hc : Int.gcd a b = 1) :
    ∃ T h k I J R : ℤ, T ≠ 0 ∧ T^3+3*b*T = 2*a ∧ Split b N T h k I J R := by
  obtain ⟨t,ht⟩ := g.zero hz
  obtain ⟨h,k,I,J,R,hs⟩ := normalize ha hn eq hc ht
  refine ⟨t,h,k,I,J,R,?_,ht,hs⟩
  intro he
  rw [he] at ht
  omega

/-- If only N is assumed nonzero, the exclusion of a zero root fails. -/
theorem degenerate : (0:ℤ)^2+1^3 = 1 ∧ Int.gcd 0 1 = 1 ∧
    (0:ℤ)^3+3*1*0 = 2*0 := by decide

end SFC3.Root
