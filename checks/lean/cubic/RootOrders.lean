import RootSplit
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace SFC3.Root
noncomputable section
abbrev v := padicValInt
variable {b N T h k I J R : ℤ} {q : ℕ}

theorem order_mul [Fact q.Prime] {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    v q (x*y) = v q x + v q y := padicValInt.mul hx hy

theorem order_pow [Fact q.Prime] (x : ℤ) (n : ℕ) :
    v q (x^n) = n*v q x := by
  unfold v padicValInt
  rw [Int.natAbs_pow,Nat.multiplicity_pow]

theorem order_zero {x : ℤ} (hx : ¬(q:ℤ) ∣ x) : v q x = 0 :=
  padicValInt.eq_zero_of_not_dvd hx

theorem order_coprime (hc : IsCoprime I J) (hq : 1 < q) :
    v q I = 0 ∨ v q J = 0 := by
  by_cases hi : (q:ℤ) ∣ I
  · right
    apply order_zero
    intro hj
    obtain ⟨u,w,e⟩ := hc
    have hd : (q:ℤ) ∣ 1 := by
      rw [← e]
      exact dvd_add (dvd_mul_of_dvd_right hi u) (dvd_mul_of_dvd_right hj w)
    have : q ∣ 1 := by exact_mod_cast hd
    exact (Nat.ne_of_gt hq) (Nat.eq_one_of_dvd_one this)
  · exact Or.inl (order_zero hi)

namespace Split
variable (z : Split b N T h k I J R)
include z

theorem order_eq (q : ℕ) [Fact q.Prime] :
    3*(v q k+v q h) + 2*v q I + v q J = 6*v q 2 + v q N := by
  have hk : k ≠ 0 := by rcases z.parity with e|e <;> omega
  have hh : h ≠ 0 := by have := z.cases_h; omega
  obtain ⟨hn,hi,hj,_⟩ := z.nz
  have he := congrArg (v q) z.product
  have ht := mul_ne_zero hk hh
  rw [order_mul (mul_ne_zero (pow_ne_zero 3 ht) (pow_ne_zero 2 hi)) hj,
      order_mul (pow_ne_zero 3 ht) (pow_ne_zero 2 hi),order_pow,order_pow,
      order_mul hk hh,order_mul (by decide : (64:ℤ) ≠ 0) hn,
      show (64:ℤ) = 2^6 by decide,order_pow] at he
  exact he

theorem order_diff (q : ℕ) [Fact q.Prime] :
    v q h + v q (I-J) = v q 3 + 2*v q R := by
  have hh : h ≠ 0 := by have := z.cases_h;omega
  obtain ⟨_,_,_,hr,hw⟩ := z.nz
  have e := congrArg (v q) z.difference
  rw [order_mul hh hw,order_mul (by decide : (3:ℤ) ≠ 0)
    (pow_ne_zero 2 hr),order_pow] at e
  exact e

theorem large (hq : 5 ≤ q) (hp : q.Prime) :
    2*v q I+v q J = v q N ∧ (v q I = 0 ∨ v q J = 0) ∧ v q (I-J) = 2*v q R := by
  have : Fact q.Prime := ⟨hp⟩
  have h2 : v q 2 = 0 := order_zero (by
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < q))
  have h3 : v q 3 = 0 := order_zero (by
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < q))
  have hh : v q h = 0 := by
    rcases z.cases_h with e|e
    · rw [e]; exact padicValInt.one
    · rw [e,h3]
  have hk : v q k = 0 := by
    rcases z.parity with e|e
    · rw [e.1]; exact padicValInt.one
    · rw [e.1,show (4:ℤ) = 2^2 by decide,order_pow,h2,mul_zero]
  have hs := z.order_eq q
  have hw := z.order_diff q
  exact ⟨by omega, order_coprime z.cop hp.one_lt, by omega⟩

theorem at_two :
    ((k = 4 ∧ v 2 I = 0 ∧ v 2 J = v 2 N) ∨
     (k = 1 ∧ v 2 J = 0 ∧ 2*v 2 I = 6+v 2 N ∧ v 2 I = 3+v 2 N/2)) ∧
    v 2 (I-J) = 2*v 2 R ∧
    (v 2 I = 0 → v 2 J = 0 → 2 ≤ v 2 (I-J)) := by
  have hh : v 2 h = 0 := by
    apply order_zero
    rcases z.cases_h with e|e <;> rw [e] <;> decide
  have ht : v 2 2 = 1 := padicValInt.self (by decide : 1 < 2)
  have hs := z.order_eq 2
  have hw := z.order_diff 2
  have h3 : v 2 3 = 0 := order_zero (by decide)
  refine ⟨?_,by omega,?_⟩
  · rcases z.parity with e|e
    · have hj : v 2 J = 0 := order_zero e.2.2.2
      have hk : v 2 k = 0 := by rw [e.1]; exact padicValInt.one
      right; exact ⟨e.1,hj,by omega,by omega⟩
    · have hi : v 2 I = 0 := order_zero e.2.2.2
      have hk : v 2 k = 2 := by rw [e.1,show (4:ℤ) = 2^2 by decide,order_pow,ht]
      left;exact ⟨e.1,hi,by omega⟩
  · intro hi hj
    have he : 2 ∣ I-J := by
      have hd : ¬ 2 ∣ I := by
        simpa [z.nz.2.1] using (padicValInt.eq_zero_iff.mp hi)
      have hf : ¬ 2 ∣ J := by
        simpa [z.nz.2.2.1] using (padicValInt.eq_zero_iff.mp hj)
      omega
    have hn := z.nz.2.2.2.2
    have hp : v 2 (I-J) ≠ 0 := by
      intro hz
      simpa [hn,he] using (padicValInt.eq_zero_iff.mp hz)
    omega

theorem at_three :
    (h = 1 ∧ v 3 I = 0 ∧ v 3 J = 0 ∧ v 3 N = 0 ∧ v 3 (I-J) = 1+2*v 3 R) ∨
    (h = 3 ∧ 3+2*v 3 I+v 3 J = v 3 N ∧ (v 3 I = 0 ∨ v 3 J = 0) ∧
      v 3 (I-J) = 2*v 3 R) := by
  have hs := z.order_eq 3
  have hw := z.order_diff 3
  have hk : v 3 k = 0 := by
    apply order_zero
    rcases z.parity with e|e <;> rw [e.1] <;> decide
  have h2 : v 3 2 = 0 := order_zero (by decide)
  have h3 : v 3 3 = 1 := padicValInt.self (by decide : 1 < 3)
  have hc := order_coprime z.cop (by decide : 1 < 3)
  rcases z.cases_h with e|e
  · have hh : v 3 h = 0 := by rw [e]; exact padicValInt.one
    have hd := z.difference
    rw [e,one_mul] at hd
    have hdiv : (3:ℤ) ∣ I-J := ⟨_,hd⟩
    have hn : ¬ (3:ℤ) ∣ I ∨ ¬ (3:ℤ) ∣ J := by
      rcases hc with c|c
      · left;simpa [z.nz.2.1] using (padicValInt.eq_zero_iff.mp c)
      · right;simpa [z.nz.2.2.1] using (padicValInt.eq_zero_iff.mp c)
    have hi : v 3 I = 0 := order_zero (by norm_num;omega)
    have hj : v 3 J = 0 := order_zero (by norm_num;omega)
    left; exact ⟨e,hi,hj,by omega,by omega⟩
  · have hh : v 3 h = 1 := by rw [e,h3]
    right;exact ⟨e,by omega,hc,by omega⟩

end Split
end
end SFC3.Root
