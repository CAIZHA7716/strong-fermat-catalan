import Factors

/-! Consecutive smooth numbers with one a multiple of 27. -/
namespace SFC3.Six
variable {x y U V W : ℕ}

theorem nine_mod (k : ℕ) : (9:ℕ)^k % 8 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

theorem no_square_neighbor (x i : ℕ) (hx : 27 ≤ x^2) (he : x^2 = 2^i+1) : False := by
  have h : 5 ≤ x := by
    by_contra g
    have := Nat.pow_le_pow_left (by omega : x ≤ 4) 2
    omega
  obtain ⟨n,hn⟩ : ∃ n, x = n+1 := ⟨x-1,by omega⟩
  rw [hn] at he
  have hm : 2^i = n*(n+2) := by nlinarith only [he]
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show n ∣ 2^i from ⟨_,hm⟩)
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show n+2 ∣ 2^i from ⟨n,by rw [hm,mul_comm]⟩)
  have hab : a ≤ b := by
    by_contra g
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ a)
    omega
  have hd : n ∣ n+2 := by rw [hb,ha];exact pow_dvd_pow 2 hab
  have hd' : n ∣ 2 := (Nat.dvd_add_right (dvd_refl n)).mp hd
  have := Nat.le_of_dvd (by decide : 0 < 2) hd'
  omega

theorem power_gap (i j : ℕ) (hh : 27 ≤ 3^j)
    (he : 3^j+1 = 2^i ∨ 2^i+1 = 3^j) : False := by
  have hi : 3 ≤ i := by
    by_contra g
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ 2)
    omega
  have h8 : 8 ∣ 2^i := pow_dvd_pow 2 hi
  let k := j/2
  have hn := nine_mod k
  have hj : j=2*k ∨ j=2*k+1 := by unfold k;omega
  rcases hj with e|e
  · have h9 : 3^j = 9^k := by rw [e,pow_mul,show (3:ℕ)^2 = 9 by decide]
    have hs : 3^j = (3^k)^2 := by rw [e,Nat.mul_comm,pow_mul]
    exact no_square_neighbor (3^k) i (by omega) (by omega)
  · have h9 : 3^j = 9^k*3 := by rw [e,pow_succ,pow_mul,show (3:ℕ)^2 = 9 by decide]
    omega

theorem consecutive (hx : 0 < x) (hy : 0 < y) (hs : Smooth x) (ht : Smooth y)
    (h : 27 ∣ x) (he : x+1=y ∨ y+1=x) : False := by
  have h27 := Nat.le_of_dvd hx h
  obtain ⟨i,hi⟩ := ht.two hy (by omega)
  have hi0 : i ≠ 0 := by intro e;rw [e,pow_zero] at hi;omega
  have hy2 : 2 ∣ y := by rw [hi];exact dvd_pow_self _ hi0
  obtain ⟨j,hj⟩ := hs.three hx (by omega)
  exact power_gap i j (by omega) (by omega)

theorem prime_support (h : Smooth x) : x = 1 ∨ 2 ∣ x ∨ 3 ∣ x := by
  by_cases hx : x=1
  · exact Or.inl hx
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hx
  rcases h p hp hd with rfl|rfl
  · exact Or.inr (Or.inl hd)
  · exact Or.inr (Or.inr hd)

theorem split27 (h : x.Coprime y) (hd : 27 ∣ x*y) : 27 ∣ x ∨ 27 ∣ y := by
  have hc (z : ℕ) (hn : ¬ 3 ∣ z) : Nat.Coprime 27 z :=
    ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr hn).pow_left 3
  rcases separate h (by decide : 1 < 3) with hx|hy
  · exact Or.inr ((hc x hx).dvd_of_dvd_mul_left hd)
  · exact Or.inl ((hc y hy).dvd_of_dvd_mul_right hd)

theorem unit_gap (hx : 0<x) (hy : 0<y) (hs : Smooth x) (ht : Smooth y)
    (hc : x.Coprime y) (hd : 27 ∣ x*y) (he : x+1=y) : False := by
  rcases split27 hc hd with h|h
  · exact consecutive hx hy hs ht h (Or.inl he)
  · exact consecutive hy hx ht hs h (Or.inr he)

theorem small_impossible (t : Triple U V W) (hw : W < 5^6) : False := by
  obtain ⟨hu,hv⟩ := t.pos
  obtain ⟨h1,h2,h3⟩ := t.cop
  have he := t.sum
  have hs := t.full.1.smooth hu (by omega)
  have ht := t.full.2.1.smooth hv (by omega)
  have hr := t.full.2.2.smooth (by omega) hw
  have unit : U=1 ∨ V=1 := by
    have ha := prime_support hs
    have hb := prime_support ht
    have hc := prime_support hr
    have e1 := separate h1 (by decide : 1<2)
    have e2 := separate h2 (by decide : 1<2)
    have e3 := separate h3 (by decide : 1<2)
    have f1 := separate h1 (by decide : 1<3)
    have f2 := separate h2 (by decide : 1<3)
    have f3 := separate h3 (by decide : 1<3)
    omega
  have hd := t.three
  rcases unit with e|e
  · rw [e,one_mul] at hd
    exact unit_gap hv (by omega) ht hr h3 hd (by omega)
  · rw [e,mul_one] at hd
    exact unit_gap hu (by omega) hs hr h2 hd (by omega)

end SFC3.Six
