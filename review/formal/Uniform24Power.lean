import Uniform24B

/-! Both 24-point comparisons at every exponent n ≥ 13. In the exceptional
square class, all prime orders away from 3 are at least 2n if nonzero. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section
namespace FC.Thirteen.Dual.Uniform
open Jet Fibre Refined Real

variable {K : Type} [Field K] [CharZero K] {a b c N n : ℕ} {t : ℤ}

open Local24

theorem high_away (hn : 13≤n) (h : Shape (c^n)) {q : ℕ} (hq : q≠3) :
    (c^n).factorization q=0 ∨ 26≤(c^n).factorization q := by
  obtain ⟨u,he⟩ := h
  by_cases hu : u=0
  · simp [he,hu]
  have hfac (p : ℕ) : n * c.factorization p = (if 3=p then 1 else 0)+2*u.factorization p := by
    have hf := congrArg (fun x : ℕ => x.factorization p) he
    rw [Nat.factorization_mul (by decide : (3:ℕ)≠0) (pow_ne_zero 2 hu),
      Finsupp.add_apply,Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,
      Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,Nat.prime_three.factorization,
      Finsupp.single_apply] at hf
    exact hf
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases hz : c.factorization q=0
  · left;simp [hz]
  have he' : c.factorization q≠1 := by
    intro h1
    have hq' := hfac q
    rw [h1,mul_one,ite_eq_right (Ne.symm hq),zero_add] at hq'
    have h3 := hfac 3
    rw [hq',mul_assoc,ite_eq_left rfl] at h3
    omega
  right
  exact le_trans (by decide : 26≤13*2) (Nat.mul_le_mul hn (by omega))

theorem special (h : ATG.Principle) (hn : 13≤n) (hp : Primitive (a^2) (b^3) (c^n))
    (hc : c^n≤b^3) (hs : Shape (c^n)) : max (b^3) (c^n)<2^221 := by
  obtain ⟨t,ht,he,hh⟩ := signed24 hp
  have hm : mx (a^2) (b^3) (c^n) ≤ 2*b^3 := by
    have h₁ := hp.2.2.2.2.2.2
    unfold mx
    omega
  have test := Project24.tests (h.high 13).toJets le_rfl a b c n hn hp hm t ht he hh
  obtain ⟨s⟩ := transfer24 hp.2.2.1 (order_ge (by omega : 6≤n) c 2)
    (Fibre.read24 hn (Test.realize test (fun _ hq _ _ _ => Test.test24 hq)))
  have d : Ledger (b^3) (c^n) 13 0.050048 0 (1/6) (37/72)
      (lg (max (b^3) (c^n))/24+Refined.K) := by
    refine ⟨s.S,s.supportB,s.supportC,s.two,s.three,s.gain,
      s.globalBound.trans (amount_bound ht hp.2.2.1),?_⟩
    intro q hq
    have hb : 3∣(b^3).factorization q := by
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul];simp
    have hl := s.clusters q hq
    simp only [ite_self,add_zero]
    by_cases h₃ : q=3
    · subst q
      have h₃ := Local24.three hb
      norm_num [localGain] at hl h₃ ⊢
      linarith only [hl,h₃]
    have hm' := high_away hn hs h₃
    have hc' := local13 (q:=q) hb (by omega :
      (c^n).factorization q=0 ∨ (c^n).factorization q=13 ∨ 26≤(c^n).factorization q)
    simp only [Extra,show (c^n).factorization q ≠ 13 by omega,ite_false,ite_self] at hc'
    linarith only [hl,hc']
  have hb := d.combine (by decide)
  rw [max_eq_left hc] at hb ⊢
  have hl : lg (b^3) < (221:ℕ)*log 2 := by
    norm_num only [Nat.cast_ofNat]
    linarith only [hb,boundK,log_two_gt_d9]
  exact small_power hp.2.1 hl

theorem power_bound (h : ATG.Geometric) (hn : 13≤n)
    (hp : Primitive (a^2) (b^3) (c^n)) :
    Box 288 (a^2) (b^3) (c^n) ∧ c^n<2^260 := by
  rcases nonexceptional h (order_ge hn c) hp with ⟨he,hs⟩|hh
  · have hx := special h.read hn hp (by omega) hs
    unfold Box mx
    omega
  exact hh

theorem max_bound (h : ATG.Geometric) (hn : 13≤n)
    (hp : Primitive (a^2) (b^3) (c^n)) :
    max (b^3) (c^n)<2^288 := by
  have hh := (power_bound h hn hp).1
  unfold Box mx at hh
  omega

end FC.Thirteen.Dual.Uniform
#print axioms FC.Thirteen.Dual.Uniform.power_bound
#print axioms FC.Thirteen.Dual.Uniform.max_bound
