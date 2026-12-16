import Basis

/-!
Multiplicity away from the primes dividing 6R. Primitive reduction is
independent of the height argument and works in all three orientations.
-/
set_option autoImplicit false
namespace FC.Campana
variable {R p k j m n d a b c A B C : ℕ}

abbrev Eligible (R p : ℕ) := p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ ¬ p ∣ R

def Full (R k n : ℕ) : Prop :=
  ∀ p, Eligible R p → n.factorization p = 0 ∨ k ≤ n.factorization p

def Supported (R n : ℕ) : Prop := ∀ p, Eligible R p → ¬ p ∣ n

theorem Full.weaken (f : Full R k n) (h : j ≤ k) : Full R j n := by
  intro q hq
  exact (f q hq).imp_right (h.trans ·)

theorem Full.mul (f : Full R k m) (g : Full R k n) (hm : 0<m) (hn : 0<n) :
    Full R k (m*n) := by
  intro q hq
  rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply]
  have := f q hq
  have := g q hq
  omega

theorem Full.pow (f : Full R k n) (j : ℕ) : Full R (j*k) (n^j) := by
  intro q hq
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  rcases f q hq with h|h
  · exact Or.inl (by rw [h,mul_zero])
  exact Or.inr (Nat.mul_le_mul_left j h)

theorem full_pow (R k n : ℕ) : Full R k (n^k) := by
  have f : Full R 1 n := fun p _ => by omega
  simpa only [mul_one] using f.pow k

theorem Supported.full (s : Supported R n) (k : ℕ) : Full R k n :=
  fun q hq => Or.inl (Nat.factorization_eq_zero_of_not_dvd (s q hq))

theorem Supported.of_dvd (s : Supported R n) (h : d ∣ n) : Supported R d :=
  fun p hp hpd => s p hp (hpd.trans h)

theorem supported_four (R : ℕ) : Supported R 4 := by
  intro q hq h
  exact hq.2.1 (Nat.prime_two.eq_one_or_self_of_dvd q
    (hq.1.dvd_of_dvd_pow (show q ∣ 2^2 from h)) |>.resolve_left hq.1.ne_one)

theorem Full.unscale (f : Full R k m) (hd : 0<d) (hn : 0<n)
    (hs : Supported R d) (he : m=d*n) : Full R k n := by
  intro q hq
  have h := f q hq
  rw [he,Nat.factorization_mul hd.ne' hn.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (hs q hq),zero_add] at h
  exact h

abbrev AddRel (a b c : ℕ) : Prop := a+b=c ∨ a+c=b ∨ b+c=a

theorem AddRel.first (h : AddRel a b c) (hb : d ∣ b) (hc : d ∣ c) : d ∣ a := by
  rcases h with he|he|he
  · exact (Nat.dvd_add_left hb).mp (he.symm ▸ hc)
  · exact (Nat.dvd_add_left hc).mp (he.symm ▸ hb)
  · exact he ▸ Nat.dvd_add hb hc

theorem AddRel.primitive (h : AddRel a b c) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hbc : b.Coprime c) : Primitive a b c := by
  refine ⟨ha,hb,hc,?_,?_,hbc,h⟩
  · have hd := AddRel.first (show AddRel c a b by unfold AddRel at *; omega)
      (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
    exact Nat.eq_one_of_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_right a b) hd)
  · have hd := AddRel.first (show AddRel b a c by unfold AddRel at *; omega)
      (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_right a c)
    exact Nat.eq_one_of_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd hd (Nat.gcd_dvd_right a c))

theorem normalize (ha : 0<A) (hb : 0<B) (hc : 0<C) (h : AddRel A B C) :
    ∃ d a b c, 0<d ∧ d=B.gcd C ∧ A=d*a ∧ B=d*b ∧ C=d*c ∧ Primitive a b c := by
  let g := B.gcd C
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hb
  have h₁ : g ∣ B := Nat.gcd_dvd_left _ _
  have h₂ : g ∣ C := Nat.gcd_dvd_right _ _
  have h₀ := h.first h₁ h₂
  have he : A=g*(A/g) := (Nat.mul_div_cancel' h₀).symm
  have hf : B=g*(B/g) := (Nat.mul_div_cancel' h₁).symm
  have hi : C=g*(C/g) := (Nat.mul_div_cancel' h₂).symm
  refine ⟨g,A/g,B/g,C/g,hg,rfl,he,hf,hi,?_⟩
  have hrel : AddRel (A/g) (B/g) (C/g) := by
    rcases h with hx|hx|hx
    · left
      exact Nat.eq_of_mul_eq_mul_left hg (by rw [mul_add,←he,←hf,←hi,hx])
    · right;left
      exact Nat.eq_of_mul_eq_mul_left hg (by rw [mul_add,←he,←hf,←hi,hx])
    · right;right
      exact Nat.eq_of_mul_eq_mul_left hg (by rw [mul_add,←he,←hf,←hi,hx])
  exact hrel.primitive (Nat.div_pos (Nat.le_of_dvd ha h₀) hg)
    (Nat.div_pos (Nat.le_of_dvd hb h₁) hg) (Nat.div_pos (Nat.le_of_dvd hc h₂) hg)
    (Nat.coprime_div_gcd_div_gcd hg)

end FC.Campana
#print axioms FC.Campana.normalize
