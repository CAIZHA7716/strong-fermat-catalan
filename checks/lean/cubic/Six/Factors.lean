import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SFC3.Six

def Full (x : ℕ) : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ x → p^6 ∣ x
def Smooth (x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ x → p = 2 ∨ p = 3
def Bad (x : ℕ) : Prop := 3^4 ∣ x ∧ ¬3^6 ∣ x
def E (U V : ℕ) : Prop := Bad U ∨ Bad V

structure Height (U V W : ℕ) : Prop where
  cap : W < 27*5^6
  uv32 : 32 ∣ U*V → W < 5^6
  evenOrd : 2 ∣ W → ¬ E U V → W < 5^6
  evenSmall : 2 ∣ W → 4^3*min U V ≤ W → W < 5^6
  ordinary : ¬ E U V → W < 7^6
  small3 : 3^3*min U V ≤ W → W < 7^6
  small9 : 9^3*min U V ≤ W → W < 5^6

structure Triple (U V W : ℕ) : Prop where
  pos : 0 < U ∧ 0 < V
  sum : U+V=W
  cop : U.Coprime V ∧ U.Coprime W ∧ V.Coprime W
  three : 27 ∣ U*V*W
  full : Full U ∧ Full V ∧ Full W

variable {x y p i j : ℕ}

theorem separate (hc : x.Coprime y) (hp : 1 < p) : ¬ p ∣ x ∨ ¬ p ∣ y := by
  by_cases h : p ∣ x
  · exact Or.inr (fun g => Nat.not_coprime_of_dvd_of_dvd hp h g hc)
  · exact Or.inl h

theorem prime_options (hp : p.Prime) : p=2 ∨ p=3 ∨ p=5 ∨ 7 ≤ p := by
  have := hp.eq_two_or_odd
  have := hp.two_le
  omega

theorem Full.smooth (hf : Full x) (hx : 0 < x) (h : x < 5^6) : Smooth x := by
  intro p hp hd
  by_cases he : 5 ≤ p
  · have := (Nat.pow_le_pow_left he 6).trans (Nat.le_of_dvd hx (hf p hp he hd))
    omega
  · have := prime_options hp
    omega

theorem Full.below_seven (hf : Full x) (hx : 0 < x) (h : x < 7^6)
    (hp : p.Prime) (hd : p ∣ x) : p=2 ∨ p=3 ∨ p=5 := by
  have := prime_options hp
  by_cases he : 7 ≤ p
  · have := (Nat.pow_le_pow_left he 6).trans (Nat.le_of_dvd hx (hf p hp (by omega) hd))
    omega
  · omega

/-- Applies to any of the three positions, including the largest. -/
theorem large_three (hf : Full x) (hx : 0 < x) (hb : 27 ∣ x)
    (h : x < 27*5^6) : Smooth x := by
  intro p hp hd
  by_cases he : 5 ≤ p
  · have h3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hc : Nat.Coprime 27 (p^6) :=
      ((hp.coprime_iff_not_dvd.mpr h3).symm.pow_left 3).pow_right 6
    have ha := Nat.le_of_dvd hx (hc.mul_dvd_of_dvd_of_dvd hb (hf p hp he hd))
    have := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left he 6)
    omega
  · have := prime_options hp
    omega

theorem Smooth.factor (h : Smooth x) (hx : 0 < x) : ∃ i j : ℕ, x = 2^i*3^j := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases he : x=1
    · exact ⟨0,0,by simpa⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨y,hy⟩ := hd
    have hn : 0 < y := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hy;omega)
    have hl : y < x := by
      rw [hy]
      have := Nat.mul_le_mul_right y hp.two_le
      omega
    have hs : Smooth y := fun q hq hq' => h q hq (dvd_trans hq' ⟨p,by rw [hy,mul_comm]⟩)
    obtain ⟨i,j,hij⟩ := ih y hl hs hn
    rcases h p hp ⟨_,hy⟩ with g|g
    · exact ⟨i+1,j,by rw [hy,hij,g,pow_succ];ring⟩
    · exact ⟨i,j+1,by rw [hy,hij,g,pow_succ];ring⟩

theorem Smooth.two (h : Smooth x) (hx : 0 < x) (hn : ¬3 ∣ x) : ∃ i : ℕ, x=2^i := by
  obtain ⟨i,j,e⟩ := h.factor hx
  have : j=0 := by
    by_contra g
    exact hn (by rw [e];exact dvd_mul_of_dvd_right (dvd_pow_self _ g) _)
  exact ⟨i, by simpa [this] using e⟩

theorem Smooth.three (h : Smooth x) (hx : 0 < x) (hn : ¬2 ∣ x) : ∃ j : ℕ, x=3^j := by
  obtain ⟨i,j,e⟩ := h.factor hx
  have : i=0 := by
    by_contra g
    exact hn (by rw [e];exact dvd_mul_of_dvd_left (dvd_pow_self _ g) _)
  exact ⟨j, by simpa [this] using e⟩

theorem pow2_cap (he : 2^i ∣ x) (h : ¬32 ∣ x) : 2^i ≤ 16 := by
  have : i ≤ 4 := by
    by_contra g
    exact h ((pow_dvd_pow 2 (by omega : 5 ≤ i)).trans he)
  exact Nat.pow_le_pow_right (by decide : 0 < 2) this

theorem pow3_cap (he : 3^j ∣ x) (h : ¬3^6 ∣ x) : 3^j ≤ 3^5 := by
  have : j ≤ 5 := by
    by_contra g
    exact h ((pow_dvd_pow 3 (by omega : 6 ≤ j)).trans he)
  exact Nat.pow_le_pow_right (by decide : 0 < 3) this

theorem bad_cap (hf : Full x) (hx : 0 < x) (h : x < 27*5^6) (hb : Bad x)
    (h32 : ¬32 ∣ x) : x ≤ 16*3^5 ∧ (¬2 ∣ x → x ≤ 3^5) := by
  have hs := large_three hf hx (dvd_trans (by decide : 27 ∣ 3^4) hb.1) h
  constructor
  · obtain ⟨i,j,e⟩ := hs.factor hx
    have h2 := pow2_cap (i:=i) ⟨_,e⟩ h32
    have h3 := pow3_cap (j:=j) ⟨_,by rw [e,mul_comm]⟩ hb.2
    exact e.le.trans (Nat.mul_le_mul h2 h3)
  · intro hn
    obtain ⟨j,e⟩ := hs.three hx hn
    exact e.le.trans (pow3_cap (j:=j) (dvd_of_eq e.symm) hb.2)

end SFC3.Six
