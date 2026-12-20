import RootOrders

/-! The two multiplicity hypotheses, with no common exponent needed for High N 11. -/
namespace SFC3.Root
variable {b N T h k I J R c : ℤ} {p q l : ℕ}

def High (N : ℤ) (l : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → 0 < v q N → l ≤ v q N

theorem power_orders (eq : N = c^p) (hq : q.Prime) : p ∣ v q N := by
  have : Fact q.Prime := ⟨hq⟩
  rw [eq,order_pow]
  exact dvd_mul_right _ _

theorem power_high (eq : N = c^p) : High N p :=
  fun _ hq hn => Nat.le_of_dvd hn (power_orders eq hq)

theorem no_three (hh : High N l) (hl : 3 < l) : v 3 N ≠ 3 := by
  have he := hh 3 (by decide)
  omega

namespace Split
variable (z : Split b N T h k I J R)
include z

theorem large_power (eq : N = c^p) (ho : Odd p) (hq : 5 ≤ q) (hp : q.Prime) :
    p ∣ v q I ∧ p ∣ v q J ∧ 2 ∣ v q (I-J) := by
  obtain ⟨he,hc,hw⟩ := z.large hq hp
  have hd := power_orders eq hp
  rw [← he] at hd
  refine ⟨?_,?_,⟨_,hw⟩⟩
  · rcases hc with hi|hj
    · rw [hi];exact dvd_zero _
    · rw [hj,add_zero] at hd
      exact (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hd
  · rcases hc with hi|hj
    · simpa [hi] using hd
    · rw [hj];exact dvd_zero _

theorem large_high (hh : High N 11) (hq : 5 ≤ q) (hp : q.Prime) :
    (0 < v q I → 6 ≤ v q I) ∧ (0 < v q J → 11 ≤ v q J) ∧
    (0 < v q (I-J) → 2 ≤ v q (I-J)) := by
  obtain ⟨he,hc,hw⟩ := z.large hq hp
  have hn := hh q hp
  omega

theorem two_power (eq : N = c^p) (ho : Odd p) :
    (k = 4 → p ∣ v 2 J) ∧
    (k = 1 → p ∣ (v 2 I-3) ∧ (v 2 I = 3 ∨ p+3 ≤ v 2 I)) := by
  have hd := power_orders eq (by decide : Nat.Prime 2)
  obtain ⟨h2,_⟩ := z.at_two
  constructor
  · intro hk
    have h : v 2 J = v 2 N := by omega
    rwa [h]
  · intro hk
    have h : 2*(v 2 I-3) = v 2 N := by omega
    have hd' := (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left
      (show p ∣ 2*(v 2 I-3) by rwa [h])
    refine ⟨hd',?_⟩
    by_cases hs : v 2 I = 3
    · exact Or.inl hs
    · have := Nat.le_of_dvd (show 0 < v 2 I-3 by omega) hd'
      omega

theorem two_high (hh : High N 11) :
    (k = 4 → v 2 J = 0 ∨ 11 ≤ v 2 J) ∧
    (k = 1 → v 2 I = 3 ∨ 9 ≤ v 2 I) := by
  have hn := hh 2 (by decide)
  have ht := z.at_two
  omega

/-- At h = 3 only the exceptional order 3 would allow both factors to be units. -/
theorem three_positive (he : v 3 N ≠ 3) (hh : h = 3) :
    v 3 (I-J) = 0 ∧
    ((0 < v 3 I ∧ v 3 I = (v 3 N-3)/2 ∧ v 3 J = 0) ∨
     (0 < v 3 J ∧ v 3 J = v 3 N-3 ∧ v 3 I = 0)) := by
  have ht := z.at_three
  have hc : IsCoprime I (I-J) := by
    obtain ⟨u,w,e⟩ := z.cop
    exact ⟨u+w,-w,by linear_combination e⟩
  have hd : IsCoprime J (I-J) := by
    obtain ⟨u,w,e⟩ := z.cop
    exact ⟨u+w,u,by linear_combination e⟩
  have hi := order_coprime hc (by decide : 1 < 3)
  have hj := order_coprime hd (by decide : 1 < 3)
  omega

theorem three_high (hn : High N l) (hl : 3 < l) (hh : h = 3) :
    ((0 < v 3 I ∧ l-3 ≤ 2*v 3 I ∧ v 3 J = 0) ∨
     (0 < v 3 J ∧ l-3 ≤ v 3 J ∧ v 3 I = 0)) := by
  have ht := z.three_positive (no_three hn hl) hh
  have he := z.at_three
  have hs := hn 3 (by decide)
  omega

theorem three_power (eq : N = c^p) (hp : 7 ≤ p) (hh : h = 3) :
    ((0 < v 3 I ∧ (p-3)/2 ≤ v 3 I ∧ v 3 J = 0) ∨
     (0 < v 3 J ∧ p-3 ≤ v 3 J ∧ v 3 I = 0)) := by
  have := z.three_high (power_high eq) (by omega) hh
  omega

theorem three_eleven (hn : High N 11) (hh : h = 3) :
    (4 ≤ v 3 I ∧ v 3 J = 0) ∨ (8 ≤ v 3 J ∧ v 3 I = 0) := by
  have := z.three_high hn (by decide) hh
  omega

end Split
end SFC3.Root
