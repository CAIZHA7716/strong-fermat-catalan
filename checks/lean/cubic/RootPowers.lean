import RootCases
import Mathlib.Data.Nat.Factorization.Basic

namespace SFC3.Root
variable {x : ℤ} {p : ℕ}

/-- Even when p is composite the factorization argument only needs its oddness
to absorb a negative sign. -/
theorem signed_power (hx : x ≠ 0) (ho : Odd p)
    (hd : ∀ q : ℕ, q.Prime → p ∣ v q x) : ∃ y : ℤ, x = y^p := by
  let n := x.natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hx
  let r := ∏ q ∈ n.primeFactors, q^(n.factorization q / p)
  have hr : r^p = n := by
    unfold r
    rw [← Finset.prod_pow]
    refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hn).symm
    apply Finset.prod_congr rfl
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have h : p ∣ n.factorization q := by
      rw [Nat.factorization_def _ hp]
      exact hd q hp
    rw [← pow_mul,Nat.div_mul_cancel h]
  have he : (r:ℤ)^p = x.natAbs := by exact_mod_cast hr
  rcases Int.natAbs_eq x with e|e
  · exact ⟨r,e.trans he.symm⟩
  · exact ⟨-r,by rw [ho.neg_pow,he];exact e⟩

theorem split_power (hx : x ≠ 0) (ho : Odd p)
    (hd : ∀ q : ℕ, 5 ≤ q → q.Prime → p ∣ v q x) :
    ∃ y : ℤ, x = 2^(v 2 x)*3^(v 3 x)*y^p ∧ ¬2 ∣ y ∧ ¬3 ∣ y := by
  have hc : IsCoprime ((2:ℤ)^v 2 x) ((3:ℤ)^v 3 x) :=
    (show IsCoprime (2:ℤ) 3 from ⟨-1,1,by decide⟩).pow_left.pow_right
  obtain ⟨z,hz⟩ := hc.mul_dvd (padicValInt_dvd x) (padicValInt_dvd x)
  have hn : z ≠ 0 := by intro e;rw [e,mul_zero] at hz; exact hx hz
  have hv (q : ℕ) (hp : q.Prime) :
      v q x = v 2 x*v q 2 + v 3 x*v q 3 + v q z := by
    have : Fact q.Prime := ⟨hp⟩
    have he := congrArg (v q) hz
    rw [order_mul (by positivity) hn,order_mul (by positivity) (by positivity),
      order_pow,order_pow] at he
    exact he
  have h2 := hv 2 (by decide)
  have h3 := hv 3 (by decide)
  have ht : v 2 2 = 1 := padicValInt.self (by decide : 1 < 2)
  have hu : v 3 3 = 1 := padicValInt.self (by decide : 1 < 3)
  rw [ht,order_zero (by decide : ¬(↑(2:ℕ):ℤ) ∣ 3),mul_one,mul_zero] at h2
  rw [hu,order_zero (by decide : ¬(↑(3:ℕ):ℤ) ∣ 2),mul_one,mul_zero] at h3
  have hz2 : v 2 z = 0 := by omega
  have hz3 : v 3 z = 0 := by omega
  have hf (q : ℕ) (hp : q.Prime) : p ∣ v q z := by
    by_cases he : q = 2
    · rw [he,hz2];exact dvd_zero _
    by_cases he' : q = 3
    · rw [he',hz3];exact dvd_zero _
    have hq : 5 ≤ q := by have := hp.eq_two_or_odd;have := hp.two_le;omega
    have heq := hv q hp
    have ha : v q 2 = 0 := order_zero (by
      exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < q))
    have hb : v q 3 = 0 := order_zero (by
      exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < q))
    rw [ha,hb,mul_zero,mul_zero,zero_add,zero_add] at heq
    rw [← heq]
    exact hd q hq hp
  obtain ⟨y,hy⟩ := signed_power hn ho hf
  have h2z : ¬ 2 ∣ z := by simpa [hn] using padicValInt.eq_zero_iff.mp hz2
  have h3z : ¬ 3 ∣ z := by simpa [hn] using padicValInt.eq_zero_iff.mp hz3
  refine ⟨y,by rw [← hy];exact hz,?_,?_⟩
  · intro h; apply h2z; rw [hy]; exact dvd_pow h (by obtain ⟨_,e⟩ := ho;omega)
  · intro h; apply h3z; rw [hy]; exact dvd_pow h (by obtain ⟨_,e⟩ := ho;omega)

theorem Split.power_pair {b N T h k I J R c : ℤ} (z : Split b N T h k I J R)
    (eq : N = c^p) (ho : Odd p) :
    ∃ i j : ℤ, I = 2^(v 2 I)*3^(v 3 I)*i^p ∧ J = 2^(v 2 J)*3^(v 3 J)*j^p ∧
      IsCoprime i j ∧ ¬2 ∣ i ∧ ¬3 ∣ i ∧ ¬2 ∣ j ∧ ¬3 ∣ j := by
  obtain ⟨i,hi,h2i,h3i⟩ := split_power z.nz.2.1 ho
    (fun _ hq hp => (z.large_power eq ho hq hp).1)
  obtain ⟨j,hj,h2j,h3j⟩ := split_power z.nz.2.2.1 ho
    (fun _ hq hp => (z.large_power eq ho hq hp).2.1)
  have li : i ∣ I := by rw [hi]; exact dvd_mul_of_dvd_right (dvd_pow_self i (by obtain ⟨_,e⟩ := ho;omega)) _
  have lj : j ∣ J := by rw [hj]; exact dvd_mul_of_dvd_right (dvd_pow_self j (by obtain ⟨_,e⟩ := ho;omega)) _
  exact ⟨i,j,hi,hj,(z.cop.of_isCoprime_of_dvd_left li).of_isCoprime_of_dvd_right lj,
    h2i,h3i,h2j,h3j⟩

end SFC3.Root
