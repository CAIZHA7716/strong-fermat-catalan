import RationalPlace
import JetDepth

/-! A signed qth power has integral logarithmic coefficient above q.
This covers the square at 2 and the cube at 3 in the same formula. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Jet
open Fibre

variable {K E : Type} [Field K] [Field E] {v : Val K} {q C a : ℕ} {t : ℤ}

theorem signed_pow (j : Lift v E) (h : Normal v q) (hq : q.Prime)
    (ha : 0<a) (ht : t.natAbs=a^q) : Log j (t:K) 0 := by
  have hp : Eqv v (q:K) 1 := by
    unfold Eqv
    rw [h q hq.pos,hq.factorization,Finsupp.single_apply,ite_eq_left rfl,Nat.cast_one]
  have hn : Eqv v (a:K) (a.factorization q:ℝ) := h a ha
  have hl : Log j ((a:K)^q) 0 := by
    simpa only [add_neg_cancel] using
      (Gauss.Jets.nlog j h hq a ha).pow hn.ne hp (by norm_num)
  have he : t=((a^q:ℕ):ℤ) ∨ t= -((a^q:ℕ):ℤ) := by omega
  rcases he with e|e
  · rw [e,Int.cast_natCast,Nat.cast_pow];exact hl
  · rw [e,Int.cast_neg,Int.cast_natCast,Nat.cast_pow,← neg_one_mul]
    exact (Gauss.Jets.log_neg1 j).mul hl (neg_ne_zero.mpr one_ne_zero)
      (pow_ne_zero q hn.ne) le_rfl

theorem normal_unit (h : Normal v q) (hc : 0<C) (hC : C.factorization q=0) :
    Eqv v (C:K) 0 := by
  have he : Eqv v (C:K) (C.factorization q:ℝ) := h C hc
  simpa only [hC,Nat.cast_zero] using he

theorem signed_quot (j : Lift v E) (h : Normal v q) (hq : q.Prime)
    (hc : 0<C) (hC : C.factorization q=0)
    (ha : 0<a) (ht : t.natAbs=a^q) : Log j ((t:K)/(C:K)) 0 := by
  have h₁ := signed_pow j h hq ha ht
  have hv := normal_unit h hc hC
  have ht' := signed_val h (t:=t) (by have : 0<a^q := pow_pos ha _;omega)
  exact h₁.div (((diff_nat j C).1.log hv).down (by norm_num)) ht'.ne hv.ne le_rfl

theorem signed_quot_value (h : Normal v q) (hc : 0<C) (hC : C.factorization q=0)
    {n : ℕ} (ha : 0<a) (ht : t.natAbs=a^n) :
    Eqv v ((t:K)/(C:K)) (n*(a.factorization q:ℝ)) := by
  have hv := normal_unit h hc hC
  have ht' := signed_val h (t:=t) (by have : 0<a^n := pow_pos ha _;omega)
  rw [ht,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.cast_mul] at ht'
  simpa only [sub_zero] using ht'.div hv

theorem odd_order (h : C.factorization 2=0) (hc : 0<C) : ¬2∣C :=
  fun hd => (Nat.ne_of_gt (Nat.prime_two.factorization_pos_of_dvd hc.ne' hd)) h

theorem odd_difference {B : ℕ} (hb : 0<B) (hc : 0<C)
    (hB : B.factorization 2=0) (hC : C.factorization 2=0)
    (ht : t.natAbs=B) (ha : 0<a) (he : ((C:ℤ)-t).natAbs=a^2) :
    1≤a.factorization 2 := by
  have b := odd_order hB hb
  have c := odd_order hC hc
  have h₂ : 2∣a^2 := by omega
  exact Nat.prime_two.factorization_pos_of_dvd ha.ne' (Nat.prime_two.dvd_of_dvd_pow h₂)

variable [CharZero K]

theorem ratio_sub (K : Type) [Field K] [CharZero K] (hc : 0<C) (t : ℤ) :
    1-(((t:ℚ)/C:ℚ):K) = ((((C:ℤ)-t:ℤ):K)/(C:K)) := by
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,Int.cast_sub,Int.cast_natCast]
  have hn : (C:K)≠0 := by exact_mod_cast hc.ne'
  field_simp

end FC.Jet
#print axioms FC.Jet.signed_quot
#print axioms FC.Jet.odd_difference
