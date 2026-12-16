import Dual24LocalOdd
import Dual24LocalTwo
import ThirteenFlags

/-! Signed integer input to the three local charts when p ∤ C.
The numerator t may be negative and the square may occur with either sign. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Dual24Local
open Jet
variable {K E : Type} [Field K] [Field E] [CharZero K]
    {v : Val K} {j : Lift v E} {z w U T : K} {q C a b : ℕ} {t : ℤ}

theorem side_three (s : Scale v 0 1) (r : RationalLaw j) (p : Eisen z w)
    (h : IntegralSide j U 1) : Thirteen.Near v z w U ∧ InChart j z w U (1/2) :=
  ⟨Thirteen.near_of_unit s p h.1.1 h.2,
    chart_of_diff (q:=3) s r p h.1.1 (fun _ => h.2) h.1.2 (by norm_num) (by norm_num)⟩

theorem either_three (s : Scale v 0 1) (r : RationalLaw j) (p : Eisen z w)
    (h : EitherSide j U 1) : Thirteen.Near v z w U ∧ InChart j z w U (1/2) := by
  rcases h with h|⟨hn,h⟩
  · exact side_three s r p h
  obtain ⟨hx,hy⟩ := side_three s r p.flip h
  exact ⟨hx.reverse hn,hy.reverse hn⟩

omit [CharZero K] in
theorem side_other (s : Scale v 0 0) (p : Eisen z w)
    (h : IntegralSide j U 0) : InChart j z w U 0 := by
  unfold InChart
  rw [neg_zero]
  exact chart_unit s p h.1.1 (by simpa using h.1.2) le_rfl

omit [CharZero K] in
theorem either_other (s : Scale v 0 0) (p : Eisen z w)
    (h : EitherSide j U 0) : InChart j z w U 0 := by
  rcases h with h|⟨hn,h⟩
  · exact side_other s p h
  exact (side_other s p.flip h).reverse hn

def lossTwo (m : ℕ) : ℝ := if m=0 then 3/2 else if m=3 then 5/3 else 2/3

theorem at_two (j : Lift v E) (hv : Normal v 2) (p : Eisen z w)
    (ha : 0<a) (hb : 0<b) (hc : 0<C) (ht : t.natAbs=b^3)
    (heq : ((C:ℤ)-t).natAbs=a^2) (hC : C.factorization 2=0)
    (hf : Poles.fibre (T^2) (((t:ℚ)/C:ℚ):K)) (hX : U^3*(T+1)=T-1) :
    InChart j z w U (lossTwo ((b^3).factorization 2)) := by
  have s : Scale v 1 0 := normal_at hv
  have r := rational_law j hv Nat.prime_two
  have hj := ratio_val hv (pow_pos hb 3) hc ht
  rw [hC,Nat.cast_zero,sub_zero] at hj
  have hl := ratio_log r hj
  unfold lossTwo
  split
  · next h₀ =>
      rw [h₀,Nat.cast_zero] at hj
      have hx := signed_quot_value hv hc hC ha heq
      rw [← ratio_sub K hc t,Nat.cast_ofNat] at hx
      have he := signed_quot j hv Nat.prime_two hc hC ha heq
      rw [← ratio_sub K hc t] at he
      have hm : 1≤(a.factorization 2:ℝ) := by
        exact_mod_cast odd_difference (pow_pos hb 3) hc h₀ hC ht ha heq
      exact two_zero s r p hf hX hj hx hm he
  · next h₀ =>
      split
      · next h₃ =>
          rw [h₃,Nat.cast_ofNat] at hj
          exact two_three s r p hf hX hj hl
      · next h₃ =>
          apply two_deep s r p hf hX hj _ hl
          have hh : (b^3).factorization 2=6 ∨ 9≤(b^3).factorization 2 := by
            rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h₀ h₃ ⊢
            omega
          exact_mod_cast hh

theorem common (j : Lift v E) (hv : Normal v q) (hq : q.Prime)
    (ha : 0<a) (hb : 0<b) (hc : 0<C) (ht : t.natAbs=b^3)
    (heq : ((C:ℤ)-t).natAbs=a^2) (hC : C.factorization q=0) :
    ∃ m h : ℝ, Eqv v (((t:ℚ)/C:ℚ):K) m ∧ (m=0 ∨ 3≤m) ∧
      Eqv v (1-(((t:ℚ)/C:ℚ):K)) (2*h) ∧ (h=0 ∨ 1≤h) ∧
      Log j (1-(((t:ℚ)/C:ℚ):K)) (-1) ∧ Reg j (1-(((t:ℚ)/C:ℚ):K)) 0 := by
  have hj := ratio_val hv (pow_pos hb 3) hc ht
  rw [hC,Nat.cast_zero,sub_zero] at hj
  have hx := signed_quot_value hv hc hC ha heq
  rw [← ratio_sub K hc t,Nat.cast_ofNat] at hx
  refine ⟨_,_,hj,?_,hx,?_,?_,(reg_one j le_rfl).sub (reg_ratio j hv hc hC t) le_rfl⟩
  · have hm : (b^3).factorization q=0 ∨ 3≤(b^3).factorization q := by
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      omega
    exact_mod_cast hm
  · exact_mod_cast (by omega : a.factorization q=0 ∨ 1≤a.factorization q)
  rw [← Rat.cast_one,← Rat.cast_sub] at hx ⊢
  exact ratio_log (rational_law j hv hq) hx

theorem at_three (j : Lift v E) (hv : Normal v 3) (p : Eisen z w)
    (ha : 0<a) (hb : 0<b) (hc : 0<C) (ht : t.natAbs=b^3)
    (heq : ((C:ℤ)-t).natAbs=a^2) (hC : C.factorization 3=0)
    (hf : Poles.fibre (T^2) (((t:ℚ)/C:ℚ):K)) (hX : U^3*(T+1)=T-1) :
    Thirteen.Near v z w U ∧ InChart j z w U (1/2) := by
  have s : Scale v 0 1 := normal_at hv
  have r := rational_law j hv Nat.prime_three
  obtain ⟨m,h,hj,hm,hx,hh,he,hr⟩ := common j hv Nat.prime_three ha hb hc ht heq hC
  have hl : Log j (((t:ℚ)/C:ℚ):K) 0 := by
    rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
    exact signed_quot j hv Nat.prime_three hc hC hb ht
  exact either_three s r p (three_integral s r hf hX hj hm hl hx hh he hr)

theorem three_flag (j : Lift v E) (hv : Normal v 3) (p : Eisen z w)
    (ha : 0<a) (hb : 0<b) (hc : 0<C) (ht : t.natAbs=b^3)
    (heq : ((C:ℤ)-t).natAbs=a^2) (hC : C.factorization 3=0)
    (hf : Poles.fibre (T^2) (((t:ℚ)/C:ℚ):K)) (hX : U^3*(T+1)=T-1) :
    ∃ y, Flag z U true y ∧ Ge v y (1/2) ∧ Diff j y (-(1/2)) := by
  obtain ⟨hn,hc⟩ := at_three j hv p ha hb hc ht heq hC hf hX
  exact hn.located p hc (by norm_num)

theorem at_other (j : Lift v E) (hv : Normal v q) (p : Eisen z w)
    (hq : q.Prime) (h₂ : q≠2) (h₃ : q≠3)
    (ha : 0<a) (hb : 0<b) (hc : 0<C) (ht : t.natAbs=b^3)
    (heq : ((C:ℤ)-t).natAbs=a^2) (hC : C.factorization q=0)
    (hf : Poles.fibre (T^2) (((t:ℚ)/C:ℚ):K)) (hX : U^3*(T+1)=T-1) :
    InChart j z w U 0 := by
  have s : Scale v 0 0 := by simpa [At,h₂,h₃] using normal_at hv
  have r := rational_law j hv hq
  obtain ⟨m,h,hj,hm,hx,hh,he,hr⟩ := common j hv hq ha hb hc ht heq hC
  exact either_other s p (other_integral s r hf hX hj hm (ratio_log r hj) hx hh he hr)

end FC.Dual24Local
#print axioms FC.Dual24Local.at_two
#print axioms FC.Dual24Local.at_three
#print axioms FC.Dual24Local.three_flag
#print axioms FC.Dual24Local.at_other
