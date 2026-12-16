import NumberFieldArch
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification

/-! From Mathlib's multiplicative discrete valuation to the additive
normalization on rational integers.  The zero element has value +∞. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FC.Fibre.Spectral.Finite
open IsDedekindDomain WithZero NumberField
variable {K : Type} [Field K]

def order (e : ℕ) (a : ℤᵐ⁰) : WithTop ℝ :=
  if a=0 then ⊤ else ↑(-(a.log : ℝ)/(e:ℝ))

theorem order_exp (e : ℕ) (m : ℤ) : order e (exp m)=↑(-(m:ℝ)/(e:ℝ)) := by
  simp [order]

theorem order_mul (e : ℕ) (a b : ℤᵐ⁰) : order e (a*b) = order e a + order e b := by
  by_cases ha : a=0
  · simp [ha,order]
  by_cases hb : b=0
  · simp [hb,order]
  rw [order,ite_eq_right (mul_ne_zero ha hb),log_mul ha hb,order,ite_eq_right ha,
    order,ite_eq_right hb,
    ← WithTop.coe_add,WithTop.coe_eq_coe,Int.cast_add]
  ring

theorem order_anti (e : ℕ) : Antitone (order e) := by
  intro a b h
  by_cases ha : a=0
  · simp [ha,order]
  have hb : b≠0 := ne_of_gt ((zero_lt_iff.mpr ha).trans_le h)
  rw [order,ite_eq_right hb,order,ite_eq_right ha,WithTop.coe_le_coe]
  exact div_le_div_of_nonneg_right
    (neg_le_neg (by exact_mod_cast (log_le_log ha hb).mpr h)) (by positivity)

def additive (e : ℕ) (v : Valuation K ℤᵐ⁰) : Jet.Val K :=
  AddValuation.of (fun x => order e (v x))
    (by simp [order]) (by simp [order])
    (fun x y => by
      apply le_trans _ (order_anti e (v.map_add x y))
      rcases le_total (v x) (v y) with h|h
      · rw [max_eq_right h]; exact min_le_right _ _
      rw [max_eq_left h]; exact min_le_left _ _)
    (fun x y => by rw [v.map_mul,order_mul])

theorem additive_apply (e : ℕ) (v : Valuation K ℤᵐ⁰) (x : K) :
    additive e v x=order e (v x) := rfl

def base (q : Nat.Primes) : HeightOneSpectrum ℤ :=
  ⟨Ideal.span {(q.val:ℤ)},
    (Ideal.span_singleton_prime (by exact_mod_cast q.prop.ne_zero : (q.val:ℤ)≠0)).mpr
      (Nat.prime_iff_prime_int.mp q.prop),
    Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast q.prop.ne_zero)⟩

theorem base_prime (q : Nat.Primes) :
    (base q).intValuation (q.val:ℤ)=exp (-1:ℤ) := by
  have hn : (q.val:ℤ)≠0 := by exact_mod_cast q.prop.ne_zero
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hn]
  change exp (-(multiplicity (base q).asIdeal (base q).asIdeal:ℤ))=_
  rw [multiplicity_self (FiniteMultiplicity.of_prime_left (base q).prime (base q).ne_bot)]
  simp

theorem base_nat (q : Nat.Primes) {n : ℕ} (hn : 0<n) :
    (base q).intValuation (n:ℤ)=exp (-(n.factorization q.val:ℤ)) := by
  let m := n / q.val^n.factorization q.val
  have hm : (base q).intValuation (m:ℤ)=1 := by
    rw [HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl]
    change (m:ℤ) ∉ Ideal.span {(q.val:ℤ)}
    rw [Ideal.mem_span_singleton,Int.ofNat_dvd]
    exact Nat.not_dvd_ordCompl q.prop hn.ne'
  have he : (n:ℤ)=(q.val:ℤ)^n.factorization q.val*(m:ℤ) := by
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self n q.val).symm
  rw [he,map_mul,map_pow,base_prime,hm,mul_one,← exp_nsmul,Int.nsmul_eq_mul]
  simp

end FC.Fibre.Spectral.Finite
#print axioms FC.Fibre.Spectral.Finite.additive
#print axioms FC.Fibre.Spectral.Finite.base_nat
