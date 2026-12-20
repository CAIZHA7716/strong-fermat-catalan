import Signed
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

namespace SFC3.Links
open Six
variable {x y z a b : ℤ} {p : ℕ}

/-- The sole height input. It concerns only qualifying signed triples. -/
def HeightInput : Prop :=
  ∀ u v w : ℤ, u ≠ 0 → v ≠ 0 → w ≠ 0 → u+v=w →
    Int.gcd u v = 1 → Int.gcd u w = 1 → Int.gcd v w = 1 →
    (27:ℤ) ∣ u*v*w → Full (u*v*w).natAbs →
    OrientedHeight u.natAbs v.natAbs w.natAbs

theorem apply_six (height : HeightInput) (e : x+y=z) (cop : IsCoprime x y)
    (hn : x*y*z ≠ 0) (h3 : 27 ∣ x*y*z) (hf : Full (x*y*z).natAbs) : False := by
  obtain ⟨hxy,hz⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hxy
  have h := Int.isCoprime_iff_gcd_eq_one.mp cop
  obtain ⟨a,b,hb⟩ := cop
  have hl : Int.gcd x z = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    refine ⟨a-b,b,?_⟩
    rw [← e]
    linear_combination hb
  have hr : Int.gcd y z = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    refine ⟨b-a,a,?_⟩
    rw [← e]
    linear_combination hb
  exact signed hx hy hz e h hl hr h3 hf (height _ _ _ hx hy hz e h hl hr h3 hf)

theorem to_full (hx : ∀ p : ℕ, p.Prime → 5 ≤ p → (p:ℤ) ∣ x → (p:ℤ)^6 ∣ x) :
    Full x.natAbs := by
  intro p hp h5 hd
  apply Int.ofNat_dvd_left.mp
  rw [Nat.cast_pow]
  exact hx p hp h5 (Int.ofNat_dvd_left.mpr hd)

theorem avoid (hp : p.Prime) (hx : ¬(p:ℤ) ∣ x) : IsCoprime (p:ℤ) x := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  exact hp.coprime_iff_not_dvd.mpr (fun h => hx (Int.ofNat_dvd_left.mpr h))

theorem unit_of_cast (hp : p.Prime) (hx : (x : ZMod p) ≠ 0) : IsCoprime (p:ℤ) x :=
  avoid hp (fun h => hx ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr h))

theorem other_unit (hc : IsCoprime x y) (hd : (p:ℤ) ∣ x) : IsCoprime (p:ℤ) y :=
  hc.of_isCoprime_of_dvd_left hd

theorem not_both [Fact p.Prime] (hc : IsCoprime x y) (hx : (x:ZMod p) = 0) :
    (y:ZMod p) ≠ 0 := by
  obtain ⟨r,s,e⟩ := hc
  have h := congrArg (fun z : ℤ => (z:ZMod p)) e
  intro hy
  push_cast at h
  simp [hx,hy] at h

theorem unit_ne (hp : p.Prime) (hx : IsCoprime (p:ℤ) x) : ¬ (p:ℤ) ∣ x := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] at hx
  exact fun hd => hp.coprime_iff_not_dvd.mp hx (Int.ofNat_dvd_left.mp hd)

theorem peel {n : ℕ} (hx : IsCoprime (p:ℤ) x) (h : (p:ℤ)^n ∣ x*y) :
    (p:ℤ)^n ∣ y := hx.pow_left.dvd_of_dvd_mul_left h

theorem square_step (hp : p.Prime) (n : ℕ) (h : (p:ℤ)^(2*n+1) ∣ x^2) :
    (p:ℤ)^(n+1) ∣ x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,pow_one] at *
    exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h
  | succ n ih =>
    have hd : (p:ℤ) ∣ x := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
      ((dvd_pow_self _ (by omega : 2*(n+1)+1 ≠ 0)).trans h)
    obtain ⟨y,hy⟩ := hd
    rw [hy,mul_pow,show 2*(n+1)+1 = 2+(2*n+1) by omega,pow_add] at h
    have hn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hg := ih ((mul_dvd_mul_iff_left (pow_ne_zero 2 hn)).mp h)
    rw [hy,pow_succ']
    exact mul_dvd_mul_left _ hg

theorem mod_three (hx : ¬3 ∣ x) (hy : ¬3 ∣ y) : 3 ∣ x+y ∨ 3 ∣ x-y := by
  have rx : x = 3*(x/3)+1 ∨ x = 3*(x/3)+2 := by omega
  have ry : y = 3*(y/3)+1 ∨ y = 3*(y/3)+2 := by omega
  rcases rx with a|a <;> rcases ry with b|b
  · exact Or.inr ⟨x/3-y/3,by omega⟩
  · exact Or.inl ⟨x/3+y/3+1,by omega⟩
  · exact Or.inl ⟨x/3+y/3+1,by omega⟩
  · exact Or.inr ⟨x/3-y/3,by omega⟩

end SFC3.Links
