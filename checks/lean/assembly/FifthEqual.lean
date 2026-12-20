import FifthRecover
import LiteratureFifth

/- Both signed fifth powers and the odd part of the fourth-fifth
   difference use one statement on the pair (S,D). -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SFC5
open FC FC.CycloFive

/-- This is an integral height input. It is implied by the 36-mark
    comparison H₀ < 114, since exp(114) < 2^165. -/
def Height (k : ℤ) : Prop :=
  ∀ x y b : ℤ, x ≠ 0 → y ≠ 0 → 0 < b → IsCoprime x y →
    x^5 - y^5 = k*b^2 → |x^5| < 2^165 ∧ |y^5| < 2^165

variable {x y S D k b : ℤ}

theorem cap33 (h : |x^5| < 2^165) : |x| < 2^33 := by
  by_contra! hn
  have hh := pow_le_pow_left₀ (show (0:ℤ)≤2^33 by decide) hn 5
  rw [abs_pow] at h
  exact (not_lt.mpr (show (2:ℤ)^165 ≤ |x|^5 from (by norm_num at hh ⊢;exact hh))) h

theorem gcd_two (hc : IsCoprime x y) (h₁ : x-y=k*S) (h₂ : x+y=k*D) :
    PrimitiveTwo S D := by
  intro z hs hd
  obtain ⟨p,q,h⟩ := hc
  obtain ⟨s,hs⟩ := hs
  obtain ⟨d,hd⟩ := hd
  rw [hs] at h₁
  rw [hd] at h₂
  exact ⟨k*((p-q)*s+(p+q)*d),by linear_combination (p-q)*h₁+(p+q)*h₂-2*h⟩

theorem rational_branch (hc : IsCoprime x y) (hb : 0<b)
    (hk : k=1 ∨ k=2) (h₁ : x-y=k*S) (h₂ : x+y=k*D) (hd : D ≠ 0)
    (he : x^5-y^5=k*b^2) (hcap : |x^5| < 2^165 ∧ |y^5| < 2^165) :
    S=1 ∧ (|D|=1 ∨ |D|=2) := by
  have hpos : 0 < k := by omega
  have hn : x ≠ y := by
    intro h;rw [h,sub_self] at he
    exact (ne_of_gt (show 0<k*b^2 by positivity)) he.symm
  have ht : S*phi x y=b^2 := by
    apply mul_left_cancel₀ hpos.ne'
    rw [←mul_assoc,←h₁,difference,he]
  have hp := pos hn
  have hS : 0 < S := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hp.le
    linarith [sq_pos_of_pos hb]
  obtain ⟨w,hw⟩ := extract hc hn (show S ∣ x-y by rw [h₁];exact dvd_mul_left _ _) ht
  have hq : IsSquare S := by
    apply Rat.isSquare_intCast_iff.mp
    have hw0 : (w:ℚ) ≠ 0 := by
      have : w ≠ 0 := by intro h;rw [h] at hw;linarith
      exact_mod_cast this
    refine ⟨(b:ℚ)/w,?_⟩
    rw [←sq,div_pow,eq_div_iff (pow_ne_zero _ hw0)]
    rw [hw] at ht
    exact_mod_cast ht
  obtain ⟨r,hr⟩ := hq
  have hm := abs_lt.mp (cap33 hcap.1)
  have hn' := abs_lt.mp (cap33 hcap.2)
  have hi : |S| < 2^34 ∧ |D| < 2^34 := by
    rw [abs_lt,abs_lt]
    rcases hk with rfl|rfl <;> omega
  refine quartic_recover hS hd (gcd_two hc h₁ h₂) hi.1 hi.2 ⟨r,by rw [sq];exact hr⟩ ?_
  have hh : (x-y)^4+10*(x-y)^2*(x+y)^2+5*(x+y)^4=16*w^2 := by
    rw [←hw];unfold phi;ring
  rw [h₁,h₂] at hh
  rcases hk with rfl|rfl
  · exact ⟨4*w,by linarith only [hh]⟩
  · exact ⟨w,by linarith only [hh]⟩

theorem no_equal_fifths (H₁ : Height 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hb : 0<b) (hc : IsCoprime x y) (he : x^5-y^5=b^2) : False := by
  have hd : x+y ≠ 0 := by
    intro h
    have hy' : y= -x := by omega
    rw [hy'] at hc he
    have h1 := hc.isUnit_of_dvd (dvd_neg.mpr (dvd_refl _))
    rcases Int.isUnit_iff.mp h1 with e|e <;> subst x <;> norm_num at he
    · exact no_gap 1 (by decide) (by decide) (by decide) he
    · linarith [sq_nonneg b]
  have hl : x^5-y^5=1*b^2 := by simpa using he
  obtain ⟨hs,hu⟩ := rational_branch hc hb (Or.inl rfl) (one_mul (x-y)).symm
    (one_mul (x+y)).symm hd hl (H₁ x y b hx hy hb hc hl)
  rcases le_total 0 (x+y) with h|h
  · rw [abs_of_nonneg h] at hu;omega
  · rw [abs_of_nonpos h] at hu;omega

/-- The existing project field, with no classification theorem supplied. -/
theorem equal_field (H₁ : Height 1) : Papers.DarmonMerel := by
  intro y z a hy hz ha hc he
  have hg : IsCoprime y z := Int.isCoprime_iff_nat_coprime.mpr hc
  exact (no_equal_fifths H₁ hy (neg_ne_zero.mpr hz)
    (show 0<(a:ℤ) by omega) hg.neg_right (by linarith only [he])).elim

theorem odd_branch (H₂ : Height 2) {A : ℤ} (hp : 0<A) (hb : 0<b)
    (hx : x ≠ 0) (hy : y ≠ 0) (hc : IsCoprime x y)
    (ho : ¬(2:ℤ) ∣ x) (ho' : ¬(2:ℤ) ∣ y)
    (h₁ : x^5=A+b^2) (h₂ : y^5=A-b^2) :
    A=122 ∧ b=11 ∧ x=3 ∧ y=1 := by
  have hl : x^5-y^5=2*b^2 := by linarith only [h₁,h₂]
  obtain ⟨S,hs⟩ : (2:ℤ) ∣ x-y := by omega
  obtain ⟨D,hd⟩ : (2:ℤ) ∣ x+y := by omega
  have hn : D ≠ 0 := by
    intro h
    have : y= -x := by omega
    rw [this] at h₂
    linarith only [hp,h₁,h₂]
  obtain ⟨h3,h4⟩ := rational_branch hc hb (Or.inr rfl) hs hd hn hl (H₂ x y b hx hy hb hc hl)
  have h5 : (x=3 ∧ y=1) ∨ (x= -1 ∧ y= -3) := by
    rcases le_total 0 D with h|h
    · rw [abs_of_nonneg h] at h4;omega
    · rw [abs_of_nonpos h] at h4;omega
  rcases h5 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have ha : A=122 := by linarith only [h₁,h₂]
    have hq : b^2=11^2 := by linarith only [h₁,h₂]
    exact ⟨ha,(sq_eq_sq_iff_eq_or_eq_neg.mp hq).resolve_right (by omega),rfl,rfl⟩
  · linarith only [hp,h₁,h₂]

end SFC5
#print axioms SFC5.equal_field
#print axioms SFC5.odd_branch
