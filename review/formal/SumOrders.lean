import MarksMore

/-! Parity for both sums and mod 3 for the Gaussian branch. -/
set_option autoImplicit false
namespace FC.Sums

theorem sq_mod4 (t : ℕ) : t^2%4=0 ∨ t^2%4=1 := by
  rw [Nat.pow_mod]
  rcases (show t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 by omega) with h|h|h|h <;>
    norm_num [h]

theorem sq_mod3 (t : ℕ) : t^2%3=0 ∨ t^2%3=1 := by
  rw [Nat.pow_mod]
  rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h <;>
    norm_num [h]

theorem sum_odd {x t y n : ℕ} (hn : 2≤n) (hc : (x^2).Coprime (t^2))
    (he : x^2+t^2=y^n) : ¬ 2 ∣ y^n := by
  intro hd
  have hy := Nat.prime_two.dvd_of_dvd_pow hd
  have h4 : 4∣y^n := (pow_dvd_pow_of_dvd hy 2).trans (pow_dvd_pow y hn)
  have hx := sq_mod4 x
  have ht := sq_mod4 t
  exact Nat.prime_two.not_dvd_one (hc.gcd_eq_one ▸
    Nat.dvd_gcd (by omega : 2 ∣ x^2) (by omega : 2 ∣ t^2))

theorem sum_three {x t B : ℕ} (hc : (x^2).Coprime (t^2)) (he : x^2+t^2=B) : ¬3∣B := by
  intro hd
  have hx := sq_mod3 x
  have ht := sq_mod3 t
  exact Nat.prime_three.not_dvd_one (hc.gcd_eq_one ▸
    Nat.dvd_gcd (by omega : 3 ∣ x^2) (by omega : 3 ∣ t^2))

theorem four_orders {x y z n : ℕ} (hn : 7 ≤ n) (hp : Primitive (x^2) (z^4) (y^n))
    (he : x^2+z^4=y^n) : ¬2 ∣ y^n := by
  rw [show z^4=(z^2)^2 by exact pow_mul z 2 2] at hp he
  exact sum_odd (by omega) hp.2.2.2.1 he

theorem six_orders {x y z : ℕ} (hp : Primitive (x^2) (y^5) (z^6))
    (he : x^2+z^6=y^5) : (¬2 ∣ y^5) ∧ (¬3 ∣ y^5) := by
  rw [show z^6=(z^3)^2 by exact pow_mul z 3 2] at hp he
  exact ⟨sum_odd (by decide) hp.2.2.2.2.1 he,sum_three hp.2.2.2.2.1 he⟩

theorem bases {x z k : ℕ} (hk : 0<k) (ha : 0<x^2) (hc : 0<z^k) : 0<x ∧ 0<z := by
  constructor
  · by_contra! h; simp [show x=0 by omega] at ha
  · by_contra! h; simp [show z=0 by omega,zero_pow hk.ne'] at hc

end FC.Sums
#print axioms FC.Sums.four_orders
#print axioms FC.Sums.six_orders
