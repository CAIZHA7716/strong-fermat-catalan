import GaussianBridgeJetBase
import JetArithmetic

/-! Normalization on positive rational integers suffices for the
rational log bound, even when the value of an integer exceeds one.
Keep signed numerators, since both signs occur in the applications. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FC.Jet
open Fibre
variable {K E : Type} [Field K] [Field E] {v : Val K} {q : ℕ}

abbrev Normal (v : Val K) (q : ℕ) := Gauss.At v q

theorem normal_at (h : Normal v q) : At v q := by
  have h₃ := h 3 (by decide)
  rw [Nat.prime_three.factorization,Finsupp.single_apply] at h₃
  unfold At
  refine ⟨Gauss.val_two h,?_,?_,?_,?_⟩
  · unfold Eqv
    simpa [eq_comm] using h₃
  all_goals split_ifs <;> norm_num
  omega

theorem signed_val (h : Normal v q) {t : ℤ} (ht : t≠0) :
    Eqv v (t:K) (t.natAbs.factorization q : ℝ) := by
  have hp : 0<t.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ht)
  have hv : Eqv v (t.natAbs:K) (t.natAbs.factorization q:ℝ) := h _ hp
  rcases (show t=(t.natAbs:ℤ) ∨ t= -(t.natAbs:ℤ) by omega) with hh|hh
  · have eq : (t:K)=(t.natAbs:K) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z:K)) hh
    rwa [eq]
  · have eq : (t:K)= -(t.natAbs:K) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z:K)) hh
    rw [eq];exact hv.neg

theorem signed_log (j : Lift v E) (h : Normal v q) (hq : Nat.Prime q) {t : ℤ} (ht : t≠0) :
    Log j (t:K) (-1) := by
  have hp : 0<t.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ht)
  have hv : Eqv v (t.natAbs:K) (t.natAbs.factorization q:ℝ) := h _ hp
  have hl := Gauss.Jets.nlog j h hq t.natAbs hp
  rcases (show t=(t.natAbs:ℤ) ∨ t= -(t.natAbs:ℤ) by omega) with hh|hh
  · have eq : (t:K)=(t.natAbs:K) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z:K)) hh
    rw [eq];exact hl
  · have eq : (t:K)= -(t.natAbs:K) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z:K)) hh
    rw [eq,← neg_one_mul]
    exact ((Gauss.Jets.log_neg1 j).down (by norm_num)).mul hl (neg_ne_zero.mpr one_ne_zero)
      hv.ne (by norm_num)

variable [CharZero K]

theorem rational_law (j : Lift v E) (h : Normal v q) (hq : Nat.Prime q) : RationalLaw j := by
  intro a ha
  have hn := Rat.num_ne_zero.mpr ha
  have hd := a.den_pos
  rw [Rat.cast_def]
  exact (signed_log j h hq hn).div (Gauss.Jets.nlog j h hq a.den hd)
    (by exact_mod_cast hn) (by exact_mod_cast hd.ne') (by norm_num)

theorem ratio_val (h : Normal v q) {t : ℤ} {B C : ℕ}
    (hb : 0<B) (hc : 0<C) (ht : t.natAbs=B) :
    Eqv v (((t:ℚ)/C:ℚ):K) ((B.factorization q:ℝ)-(C.factorization q:ℝ)) := by
  have h₁ := signed_val h (t:=t) (by omega)
  rw [ht] at h₁
  have h₂ : Eqv v (C:K) (C.factorization q:ℝ) := h C hc
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast];exact h₁.div h₂

end FC.Jet
#print axioms FC.Jet.rational_law
#print axioms FC.Jet.ratio_val
