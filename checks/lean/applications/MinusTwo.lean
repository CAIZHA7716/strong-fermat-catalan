import MordellDenominator
set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option maxRecDepth 5000
namespace SFC12.Denom.MinusTwo

def addP (n : ℕ) (xy : ℚ × ℚ) : ℚ × ℚ :=
  let x := xy.1
  let y := xy.2
  let t := if n = 0 then (27:ℚ)/10 else (y-5)/(x-3)
  let u := t^2-x-3
  (u,t*(3-u)-5)

/-- Coordinates of (n+1)P using the rational addition formulas. -/
def coords : ℕ → ℚ × ℚ
  | 0 => (3,5)
  | n+1 => addP n (coords n)

def witness : ℕ → ℕ
  | 2 => 5
  | 3 => 19
  | 4 => 5
  | 5 => 29
  | 6 => 5
  | 7 => 769
  | 8 => 5
  | 9 => 19
  | 10 => 29
  | 11 => 263
  | 12 => 5
  | 13 => 229
  | 14 => 5
  | 15 => 19
  | 16 => 5
  | 17 => 101
  | 18 => 5
  | 19 => 13
  | 20 => 29
  | 21 => 19
  | _ => 0

def Test (n : ℕ) : Prop :=
  let p := witness n
  let d := (coords (n-1)).1.den
  p.Prime ∧ 5 ≤ p ∧ p^2 ∣ d ∧ ¬ p^4 ∣ d

instance decTest (n : ℕ) : Decidable (Test n) := by unfold Test; dsimp only; infer_instance
set_option maxHeartbeats 800000 in
theorem small : ∀ i : Fin 20, Test (i.val + 2) := by decide +kernel

theorem oddX {X Y Z : ℕ} (hc : Nat.Coprime X Z) (he : X^3=Y^2+2*Z^6) : ¬ 2 ∣ X := by
  intro hx
  have hz : ¬ 2 ∣ Z := fun e => Nat.prime_two.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hx e)
  have hm : (X % 4)^3 % 4 = ((Y % 4)^2+2*(Z % 4)^6) % 4 := by
    have h := congrArg (· % 4) he
    simpa only [Nat.pow_mod, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.reduceMod] using h
  have hq : ∀ a b c : Fin 4, a.val % 2 = 0 → c.val % 2 ≠ 0 →
      a.val^3 % 4 ≠ (b.val^2 + 2*c.val^6) % 4 := by decide +kernel
  exact hq ⟨X % 4,by omega⟩ ⟨Y % 4,by omega⟩ ⟨Z % 4,by omega⟩ (by dsimp; omega)
    (by dsimp; omega) hm

/-- The two assumptions about multiples of (3,5) still needed here are the
height lower bound and identification of Z² with the x-denominator obtained
by the chord-and-tangent recursion. The second is used only up to n=21. -/
theorem simple (loss : SixLoss) {n X Y Z : ℕ} (hn : 2 ≤ n)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (hc : Nat.Coprime X Z) (he : X^3 = Y^2+2*Z^6)
    (ht : 3^(3*n^2) ≤ 9*X^3)
    (hcoords : n ≤ 21 → (coords (n-1)).1.den = Z^2) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Z ∧ ¬p^2 ∣ Z := by
  by_contra h
  have hu : Singles Z 1 := fun p pr h5 hd hs => (h ⟨p,pr,h5,hd,hs⟩).elim
  have hm : Missing 2 Z 1 := by
    intro p _ h5 h2 _
    have := Nat.le_of_dvd (by decide) h2
    omega
  have rel : Relation (Y^2) (X^3) (2*Z^6) := Or.inr (Or.inl he.symm)
  let g := Nat.gcd (Y^2) (X^3)
  have gy : g ∣ Y^2 := Nat.gcd_dvd_left _ _
  have gx : g ∣ X^3 := Nat.gcd_dvd_right _ _
  have gZ : Nat.Coprime g Z := Nat.Coprime.of_dvd_left gx (hc.pow_left 3)
  have gd : g ∣ 2 := (gZ.pow_right 6).dvd_of_dvd_mul_right (divides_third rel gy gx)
  have hg : g = 1 := by
    have g2 : g ≠ 2 := fun e => oddX hc he (Nat.prime_two.dvd_of_dvd_pow (e ▸ gx))
    have gn : 0 < g := Nat.gcd_pos_of_pos_left _ (by positivity)
    have := Nat.le_of_dvd (by decide) gd
    omega
  have hX := (reduce loss hx hy (by decide) hz hc rel (by decide) (by decide) hm hu).1
  change X^3 < g * _ at hX
  rw [hg,one_pow,one_pow,mul_one,mul_one,one_mul] at hX
  have hn' : n ≤ 21 := by
    by_contra hn'
    have hj : 9 * (2:ℕ)^2230 < 3^(3*22^2) := by decide +kernel
    have e : 22^2 ≤ n^2 := Nat.pow_le_pow_left (by omega) _
    exact (lt_irrefl _ (lt_of_le_of_lt ht ((Nat.mul_lt_mul_of_pos_left hX (by decide)).trans
      (hj.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 3 e)))))).elim
  have test := small ⟨n-2,by omega⟩
  change Test (n-2+2) at test
  rw [Nat.sub_add_cancel hn] at test
  unfold Test at test
  dsimp only at test
  rw [hcoords hn'] at test
  obtain ⟨pr,h5,hd,hs⟩ := test
  refine h ⟨_,pr,h5,pr.dvd_of_dvd_pow ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd),?_⟩
  intro h2
  apply hs
  rw [show 4 = 2*2 by decide, pow_mul]
  exact pow_dvd_pow_of_dvd h2 2

end SFC12.Denom.MinusTwo
#print axioms SFC12.Denom.MinusTwo.small
#check SFC12.Denom.MinusTwo.simple
#print axioms SFC12.Denom.MinusTwo.simple
