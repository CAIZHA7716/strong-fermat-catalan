import FifthEqual
import FifthProjection
import Factor

/- Split A²-b⁴=z⁵ using signed integers. In the even branch the common
   factor 2 contributes a factor 4 to exactly one of the two legs. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SFC5
variable {x y z A b : ℤ}

theorem fifth_factor (h : IsCoprime x y) (he : x*y=z^5) : ∃ u : ℤ, x=u^5 := by
  obtain ⟨u,e,hue⟩ := exists_associated_pow_of_mul_eq_pow' h he
  have hu : (e:ℤ)^5 = e := by
    rcases Int.isUnit_iff.mp e.isUnit with h|h <;> rw [h] <;> norm_num
  refine ⟨u*(e:ℤ),?_⟩
  rw [mul_pow,hu,hue]

theorem fifth_pair (h : IsCoprime x y) (he : x*y=z^5) :
    ∃ u v : ℤ, x=u^5 ∧ y=v^5 ∧ z=u*v ∧ IsCoprime u v := by
  obtain ⟨u,rfl⟩ := fifth_factor h he
  obtain ⟨v,rfl⟩ := fifth_factor h.symm ((mul_comm _ _).trans he)
  have h₁ : IsCoprime u (v^5) :=
    h.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide))
  refine ⟨u,v,rfl,rfl,?_,h₁.of_isCoprime_of_dvd_right (dvd_pow_self _ (by decide))⟩
  apply (show Odd 5 by decide).pow_injective
  change z^5=(u*v)^5
  rw [mul_pow,he]

theorem cop_two (h : ¬ (2:ℤ) ∣ x) : IsCoprime x 2 := by
  rw [Int.isCoprime_iff_nat_coprime]
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by rw [←Int.natCast_dvd]; exact h)).symm

theorem cop_from_diff (hg : IsCoprime b z) (he : A^2-b^4=z^5) : IsCoprime A (b^2) := by
  have hh : IsCoprime (z^5) (b^2) := hg.symm.pow_left.pow_right
  have ht := hh.add_mul_right_left (b^2)
  rw [show z^5+b^2*b^2=A^2 by linarith only [he]] at ht
  exact ht.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide))

def EvenCase (A b z : ℤ) : Prop :=
  ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ IsCoprime s t ∧ ¬(2:ℤ) ∣ s ∧ b^2=s^5+8*t^5 ∧
    z= -2*s*t ∧ (A=s^5-8*t^5 ∨ A=8*t^5-s^5)

theorem half_step {u v : ℤ} (hc : IsCoprime u v) (hu : ¬(2:ℤ) ∣ u)
    (hz : z ≠ 0) (he : u*(4*v)=(-z)^5)
    (hs : b^2=u+v) (hd : A=u-v ∨ A=v-u) : EvenCase A b z := by
  have h4 : IsCoprime u 4 := (cop_two hu).pow_right (n:=2)
  obtain ⟨s,w,h1,h2,h3,h4'⟩ := fifth_pair (h4.mul_right hc) he
  have hw : (2:ℤ) ∣ w := by
    have hh : (2:ℤ) ∣ w^5 := ⟨2*v,by linarith only [h2]⟩
    exact Int.Prime.dvd_pow' Nat.prime_two hh
  obtain ⟨t,rfl⟩ := hw
  have ht : v=8*t^5 := by linarith only [h2]
  have h5 : z= -2*s*t := by linarith only [h3]
  refine ⟨s,t,?_,?_,h4'.of_isCoprime_of_dvd_right (dvd_mul_left _ _),?_,?_,h5,?_⟩
  · intro h;apply hz;rw [h5,h];ring
  · intro h;apply hz;rw [h5,h];ring
  · intro h;apply hu;rw [h1];exact h.trans (dvd_pow_self _ (by decide))
  · rw [hs,h1,ht]
  · rwa [h1,ht] at hd

theorem both_even (hg : IsCoprime A (b^2)) (hz : z ≠ 0) (he : A^2-b^4=z^5)
    (hk : (2:ℤ) ∣ A+b^2) : EvenCase A b z := by
  obtain ⟨u,hu⟩ := hk
  obtain ⟨v,hv⟩ : (2:ℤ) ∣ b^2-A := by omega
  have hA : A = u-v := by omega
  have hb : b^2 = u+v := by omega
  obtain ⟨p,q,h⟩ := hg
  rw [hA,hb] at h
  have hc : IsCoprime u v := ⟨p+q,q-p,by linear_combination h⟩
  have hmul : u*(4*v)=(-z)^5 := by
    rw [show b^4=(b^2)^2 by ring,hA,hb] at he
    linear_combination -he
  by_cases h₂ : (2:ℤ) ∣ u
  · have hv' : ¬(2:ℤ) ∣ v := by
      intro h₃
      obtain ⟨m,n,e⟩ := hc
      have hh := dvd_add (dvd_mul_of_dvd_right h₂ m) (dvd_mul_of_dvd_right h₃ n)
      rw [e] at hh
      omega
    exact half_step hc.symm hv' hz (by linarith only [hmul])
      (hb.trans (add_comm _ _)) (Or.inr hA)
  · exact half_step hc h₂ hz hmul hb (Or.inl hA)

theorem both_odd (H₂ : Height 2) (ha : 0<A) (hb : 0<b) (hg : IsCoprime A (b^2))
    (he : A^2-b^4=z^5) (hk : ¬(2:ℤ) ∣ A+b^2) :
    A=122 ∧ b=11 ∧ z=3 := by
  have ht : IsCoprime (A+b^2) (b^2) := by simpa using hg.add_mul_right_left 1
  have hc : IsCoprime (A+b^2) (A-b^2) := by
    have h := (((cop_two hk).mul_right ht).neg_right).add_mul_left_right 1
    rwa [show -(2*b^2)+(A+b^2)*1=A-b^2 by ring] at h
  obtain ⟨x,y,hx,hy,hh,hxy⟩ := fifth_pair (z:=z) hc (by linear_combination he)
  have h0 {w : ℤ} (hw : ¬(2:ℤ) ∣ w^5) : ¬(2:ℤ) ∣ w :=
    fun h => hw (h.trans (dvd_pow_self _ (by decide)))
  have h₁ : ¬(2:ℤ) ∣ x := h0 (by rw [←hx];exact hk)
  have h₂ : ¬(2:ℤ) ∣ y := h0 (by rw [←hy];omega)
  obtain ⟨h3,h4,h5,h6⟩ := odd_branch H₂ ha hb (by omega) (by omega) hxy h₁ h₂ hx.symm hy.symm
  exact ⟨h3,h4,by rw [hh,h5,h6];norm_num⟩

theorem split_diff (H₂ : Height 2) (ha : 0<A) (hb : 0<b) (hz : z ≠ 0)
    (hg : IsCoprime b z) (he : A^2-b^4=z^5) :
    (A=122 ∧ b=11 ∧ z=3) ∨ EvenCase A b z := by
  have ht := cop_from_diff hg he
  by_cases hk : (2:ℤ) ∣ A+b^2
  · exact Or.inr (both_even ht hz he hk)
  · exact Or.inl (both_odd H₂ ha hb ht he hk)

end SFC5
#print axioms SFC5.split_diff
