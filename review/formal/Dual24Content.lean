import Dual24Gauss

/-! The dyadic content is 4 exactly when the numerator is even.
For odd primes only the coefficient of degree three is needed beyond
the leading coefficient. At 2 use the coefficient of degree twelve. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Thirteen.Dual
open Jet Fibre Polynomial

def content (q m : ℕ) : ℝ := if q=2 ∧ m≠0 then 2 else 0
def credit (q m : ℕ) : ℝ := if q=2 ∧ m≠0 then 1/12 else 0

theorem credit_eq (q m : ℕ) : 24*credit q m=content q m := by
  unfold credit content
  split <;> norm_num

variable {K : Type} [Field K] {v : Val K} {q B N : ℕ} {a : ℝ} {x y : K} {t : ℤ}

private theorem integer_ge (hv : Normal v q) (n : ℤ) : Ge v (n:K) 0 := by
  by_cases hn : n=0
  · rw [hn,Int.cast_zero];exact Ge.zero _ _
  exact (signed_val hv hn).ge.down (by positivity)

private theorem coeffs_bound (hv : Normal v q) (h₄ : Ge v 4 a)
    (hx : Ge v x a) (hy : Ge v y 0) : Bounds v (poly x y) a := by
  have hlin (p r : ℤ) : Ge v ((p:K)*(4*y)+(r:K)*x) a := by
    exact (((integer_ge hv p).mul (h₄.mul hy)).down (by linarith)).add
      (((integer_ge hv r).mul hx).down (by linarith))
  have h₁ : Ge v (32*y-4*x) a := by
    convert hlin 8 (-4) using 1
    push_cast
    ring
  have h₂ : Ge v (-240*y-4*x) a := by
    convert hlin (-60) (-4) using 1
    push_cast
    ring
  have h₃ : Ge v (696*y+4*x) a := by
    convert hlin 174 4 using 1
    push_cast
    ring
  have h₅ : Ge v (-980*y+10*x) a := by
    convert hlin (-245) 10 using 1
    push_cast
    ring
  unfold poly
  repeat' apply Bounds.add
  all_goals apply single_bound
  all_goals first | exact h₁ | exact h₂ | exact h₃ | exact h₅ | exact hx.neg

theorem content_lower (hv : Normal v q) (hb : 0<B) (ht : t.natAbs=B)
    (ho : B.factorization q=0 ∨ 3≤B.factorization q) (N : ℕ) :
    Bounds v (poly (t:K) (N:K)) (content q (B.factorization q)) := by
  have ht' := signed_val hv (t:=t) (by omega)
  rw [ht] at ht'
  have hn : Ge v (N:K) 0 := by simpa only [Int.cast_natCast] using integer_ge hv N
  have h₄ := (normal_at hv).two.pow 2
  norm_num at h₄
  apply coeffs_bound hv _ _ hn
  · apply h₄.ge.down
    unfold content
    split_ifs <;> norm_num
    tauto
  · apply ht'.ge.down
    unfold content
    split
    next h =>
      have hh := ho.resolve_left h.2
      exact_mod_cast (show 2≤B.factorization q by omega)
    · positivity

theorem content_upper (hv : Normal v q) (hq : q.Prime) (hb : 0<B) (hn : 0<N)
    (ht : t.natAbs=B) (hp : B.gcd N=1)
    (ho : B.factorization q=0 ∨ 3≤B.factorization q)
    (h : Bounds v (poly (t:K) (N:K)) a) :
    a≤content q (B.factorization q) := by
  have ht' := signed_val hv (t:=t) (by omega)
  rw [ht] at ht'
  rcases ho with hz|hm
  · have hh := h 24
    rw [coeff_top] at hh
    simpa [content,hz] using hh.bound ht'.neg
  have hm' : (3:ℝ)≤B.factorization q := by exact_mod_cast hm
  have hne : B.factorization q≠0 := by omega
  have hN : Eqv v (N:K) 0 := by
    have hv' : Eqv v (N:K) (N.factorization q:ℝ) := hv N hn
    rwa [other_zero hq ((Nat.gcd_comm N B).trans hp) hne,Nat.cast_zero] at hv'
  have h₂ := (normal_at hv).two
  by_cases hq₂ : q=2
  · subst q
    norm_num at h₂
    have hu : Eqv v (245:K) 0 := by
      have hu' : Eqv v ((245:ℕ):K) ((245:ℕ).factorization 2:ℝ) := hv 245 (by decide)
      rw [Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬2∣(245:ℕ))] at hu'
      simpa using hu'
    have hl : Eqv v (-980*(N:K)) 2 := by
      rw [show (-980:K)= -(245*2^2) by norm_num]
      exact ((hu.mul (h₂.pow 2)).neg.mul hN).shift (by norm_num)
    have hr : Ge v (10:K) 0 := by simpa using integer_ge hv 10
    have he := hl.add_ge (hr.mul ht'.ge) (by linarith)
    have hh := h 12
    simp only [poly,coeff_add,coeff_C_mul_X_pow] at hh
    norm_num at hh
    rw [neg_mul] at he
    simpa [content,hne] using hh.bound he
  · rw [ite_eq_right hq₂] at h₂
    have hl : Eqv v (32*(N:K)) 0 := by
      rw [show (32:K)=2^5 by norm_num]
      exact ((h₂.pow 5).mul hN).shift (by norm_num)
    have hr : Ge v (4:K) 0 := by simpa using integer_ge hv 4
    have he := hl.sub_ge (hr.mul ht'.ge) (by linarith)
    have hh := h 3
    simp only [poly,coeff_add,coeff_C_mul_X_pow] at hh
    norm_num at hh
    simpa [content,hq₂] using hh.bound he

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.content_lower
#print axioms FC.Thirteen.Dual.content_upper
