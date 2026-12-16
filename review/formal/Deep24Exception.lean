import Deep24
import PowerfulHeight

/- A single height box for a square, a cube and a 13-full denominator,
   except possibly in one square class. There only prime orders
   below 18 away from 3 can matter. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace FC.Thirteen.Dual.Uniform
open Jet Fibre Refined Real Local24
variable {N a b d : ℕ}

/-- No power representation of the last term is required. -/
theorem away_height (h : ATG.Principle) (deep : Deep N) (hp : Primitive (a^2) (b^3) N)
    (hc : N≤b^3)
    (h18 : ∀ q : ℕ, q≠3 → N.factorization q=0 ∨ 18≤N.factorization q) :
    max (b^3) N<2^221 := by
  obtain ⟨t,ht,he,hh⟩ := signed24 hp
  obtain ⟨s⟩ := obtain_deep deep h hp ht he hh
  have d : Ledger (b^3) N 13 0.050048 0 (1/6) (37/72)
      (lg (max (b^3) N)/24+Refined.K) := by
    refine ⟨s.S,s.supportB,s.supportC,s.two,s.three,s.gain,
      s.globalBound.trans (amount_bound ht hp.2.2.1),?_⟩
    intro q hq
    have hb : 3∣(b^3).factorization q := by
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul];simp
    have hl := s.clusters q hq
    simp only [ite_self,add_zero]
    by_cases h₃ : q=3
    · subst q
      have ht' := Local24.three hb
      norm_num [localGain] at hl ht' ⊢
      linarith only [hl,ht']
    have hm := h18 q h₃
    have hc' := Local24.local_bound q hb
      (by omega : N.factorization q=0 ∨ 17≤N.factorization q)
    rw [ite_eq_right (show N.factorization q≠17 by omega),add_zero] at hc'
    linarith only [hl,hc']
  have hb := d.combine (by decide)
  rw [max_eq_left hc] at hb ⊢
  have hl : lg (b^3) < (221:ℕ)*log 2 := by
    norm_num only [Nat.cast_ofNat]
    linarith only [hb,boundK,log_two_gt_d9]
  exact small_power hp.2.1 hl

theorem fifth_away (hd : Orders 3 d) (hs : Shape (d^5)) {q : ℕ} (hq : q≠3) :
    (d^5).factorization q=0 ∨ 18≤(d^5).factorization q := by
  obtain ⟨u,he⟩ := hs
  by_cases hu : u=0
  · simp [he,hu]
  have hf := congrArg (fun x : ℕ => x.factorization q) he
  rw [Nat.factorization_mul (by decide : (3:ℕ)≠0) (pow_ne_zero 2 hu),
    Finsupp.add_apply,Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,
    Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,Nat.prime_three.factorization,
    Finsupp.single_apply,ite_eq_right (Ne.symm hq)] at hf
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  have := hd q
  omega

theorem fifth_height (g : ATG.Geometric) (hd : Orders 3 d) (hp : Primitive (a^2) (b^3) (d^5)) :
    Box 288 (a^2) (b^3) (d^5) ∧ d^5<2^260 := by
  have deep : Deep (d^5) := Multiplicity.lift_orders hd (by decide)
  rcases nonexceptional g deep hp with ⟨he,hs⟩|hh
  · have hx := away_height g.read deep hp (by omega) (fun _ hq => fifth_away hd hs hq)
    unfold Box mx
    omega
  exact hh

end FC.Thirteen.Dual.Uniform
#print axioms FC.Thirteen.Dual.Uniform.away_height
#print axioms FC.Thirteen.Dual.Uniform.fifth_height
