import LinkCore
namespace SFC3.Links

def High11 (N : ℤ) := ∀ p : ℕ, p.Prime → (p:ℤ) ∣ N → (p:ℤ)^11 ∣ N

namespace L36

def L (x y : ℤ) := x*y*(x^2-y^2)*(x^2-9*y^2)
def n (x y : ℤ) := x^2+3*y^2
def R (x y : ℤ) := (n x y)^6-432*(L x y)^2
def A (x y : ℤ) := x*y*(x+y)
def D (x y : ℤ) := (x-y)*(x^2-9*y^2)

def Equation (x y b N : ℤ) :=
  (R x y)^3*N = -4*3^6*(n x y)^12*(L x y)^2*b^3

variable {x y b N : ℤ} {p : ℕ}

theorem factor (x y : ℤ) : L x y = A x y * D x y := by unfold L A D; ring

theorem units (hp : p.Prime) (h3 : 3 ≤ p) (hc : IsCoprime x y)
    (hx : ¬3 ∣ x) (hd : (p:ℤ) ∣ A x y) :
    IsCoprime (p:ℤ) (n x y) ∧ IsCoprime (p:ℤ) (D x y) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  unfold A at he
  push_cast at he
  have both : ((x:ZMod p)^2+3*(y:ZMod p)^2 ≠ 0) ∧
      (((x:ZMod p)-y)*(x^2-9*(y:ZMod p)^2) ≠ 0) := by
    rcases mul_eq_zero.mp he with h|h
    · rcases mul_eq_zero.mp h with ex|ey
      · have hy := not_both hc ex
        have hne : p ≠ 3 := by
          intro g
          have hdx := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ex
          rw [g] at hdx
          exact hx hdx
        have ht : (3:ZMod p) ≠ 0 := by
          exact_mod_cast (ZMod.natCast_eq_zero_iff 3 p).not.mpr
            (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
        rw [ex,show (9:ZMod p) = 3^2 by ring]
        simp [hy,ht]
      · have hx' := not_both hc.symm ey
        rw [ey]
        simp [hx']
    · have hy : (y:ZMod p) ≠ 0 := by
        intro ey
        exact not_both hc.symm ey (by simpa [ey] using h)
      have ex : (x:ZMod p) = -y := eq_neg_of_add_eq_zero_left h
      rw [ex]
      constructor
      · convert mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 hy) using 1
        ring
      · convert mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 3 hy) using 1
        ring
  refine ⟨unit_of_cast hp ?_,unit_of_cast hp ?_⟩
  · unfold n
    push_cast
    exact both.1
  · unfold D
    push_cast
    exact both.2

theorem norm_unit (hp : p.Prime) (h3 : 3 ≤ p) (hc : IsCoprime x y)
    (hx : ¬3 ∣ x) (hL : (p:ℤ) ∣ L x y) : IsCoprime (p:ℤ) (n x y) := by
  have : Fact p.Prime := ⟨hp⟩
  apply unit_of_cast hp
  intro he
  unfold n at he
  push_cast at he
  by_cases h : p = 3
  · subst p
    have hx0 : (x:ZMod 3) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr hx
    rw [show (3:ZMod 3) = 0 by exact_mod_cast (ZMod.natCast_eq_zero_iff 3 3).mpr (dvd_refl _),zero_mul,add_zero] at he
    exact pow_ne_zero 2 hx0 he
  have h2 : (2:ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have ht : (3:ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 3 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hy : (y:ZMod p) ≠ 0 := by
    intro e
    exact pow_ne_zero 2 (not_both hc.symm e) (by simpa [e] using he)
  have hu : (x:ZMod p) ≠ 0 := by
    intro e
    exact mul_ne_zero ht (pow_ne_zero 2 hy) (by simpa [e] using he)
  have h1 : (x:ZMod p)^2-y^2 ≠ 0 := by
    rw [show (x:ZMod p)^2-y^2 = -(2^2*y^2) by linear_combination he]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 hy))
  have h9 : (x:ZMod p)^2-9*y^2 ≠ 0 := by
    rw [show (x:ZMod p)^2-9*y^2 = -(3*2^2*y^2) by linear_combination he]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht (pow_ne_zero 2 h2)) (pow_ne_zero 2 hy))
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hL
  unfold L at e
  push_cast at e
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu hy) h1) h9 e

theorem local_order (hp : p.Prime) (h3 : 3 ≤ p) (hc : IsCoprime x y)
    (hx : ¬3 ∣ x) (hL : (p:ℤ) ∣ L x y) (hb : IsCoprime b N)
    (high : High11 N) (eq : Equation x y b N) :
    IsCoprime (p:ℤ) (R x y) ∧ (p:ℤ) ∣ N ∧ ¬ (p:ℤ) ∣ b ∧
    (p:ℤ)^11 ∣ 3^6 * (L x y)^2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn := norm_unit hp h3 hc hx hL
  have hR : IsCoprime (p:ℤ) (R x y) := by
    apply unit_of_cast hp
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr (unit_ne hp hn)
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hL
    unfold R
    push_cast
    simp [h2,h1]
  unfold Equation at eq
  have hN : (p:ℤ) ∣ N := by
    apply (hR.pow_right (n:=3)).dvd_of_dvd_mul_left
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hL (by decide)) _) _
  have h4 : IsCoprime (p:ℤ) (-4) := by
    have h2 : IsCoprime (p:ℤ) 2 := avoid hp (by
      exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))
    rw [show (-4:ℤ) = -(2^2) by decide]
    exact h2.pow_right.neg_right
  have hunit : IsCoprime (p:ℤ) (-4*(n x y)^12*b^3) :=
    (h4.mul_right hn.pow_right).mul_right (other_unit hb.symm hN).pow_right
  refine ⟨hR,hN,unit_ne hp (other_unit hb.symm hN),peel hunit ?_⟩
  have ht := dvd_mul_of_dvd_right (high p hp hN) ((R x y)^3)
  rw [eq] at ht
  convert ht using 1
  ring

theorem full_L (hc : IsCoprime x y) (hx : ¬3 ∣ x) (hb : IsCoprime b N)
    (high : High11 N) (eq : Equation x y b N) : Six.Full (L x y).natAbs := by
  apply to_full
  intro p hp h5 hd
  have ht := (local_order hp (by omega) hc hx hd hb high eq).2.2.2
  have hu : IsCoprime (p:ℤ) 3 := avoid hp (by
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p))
  exact square_step hp 5 (peel hu.pow_right ht)

theorem transfer (hp : p.Prime) (h3 : 3 ≤ p) (hc : IsCoprime x y)
    (hx : ¬3 ∣ x) (hd : (p:ℤ) ∣ A x y) (hb : IsCoprime b N)
    (high : High11 N) (eq : Equation x y b N) :
    (p:ℤ)^11 ∣ 3^6 * (A x y)^2 := by
  obtain ⟨_,hD⟩ := units hp h3 hc hx hd
  have hL : (p:ℤ) ∣ L x y := by rw [factor];exact dvd_mul_of_dvd_left hd _
  have ht := (local_order hp h3 hc hx hL hb high eq).2.2.2
  rw [factor,mul_pow,← mul_assoc,mul_comm _ ((D x y)^2)] at ht
  exact peel hD.pow_right ht

theorem selected (hc : IsCoprime x y) (hx : ¬3 ∣ x)
    (ha : 3 ∣ A x y) (hb : IsCoprime b N) (high : High11 N) (eq : Equation x y b N) :
    27 ∣ y*(x+y) ∧ Six.Full (A x y).natAbs := by
  constructor
  · have ht := transfer (by decide : Nat.Prime 3) le_rfl hc hx ha hb high eq
    change (3:ℤ)^11 ∣ 3^6 * (A x y)^2 at ht
    rw [show 11 = 6+(2*2+1) from rfl,pow_add] at ht
    have hd := square_step (by decide : Nat.Prime 3) 2
      ((mul_dvd_mul_iff_left (by decide : (3:ℤ)^6 ≠ 0)).mp ht)
    unfold A at hd
    rw [mul_assoc] at hd
    exact peel (avoid (by decide : Nat.Prime 3) hx) hd
  · apply to_full
    intro p hp h5 hd
    have ht := transfer hp (by omega) hc hx hd hb high eq
    have hu : IsCoprime (p:ℤ) 3 := avoid hp (by
      exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p))
    exact square_step hp 5 (peel hu.pow_right ht)

theorem choose_sign (hc : IsCoprime x y) (hx : ¬3 ∣ x) (hb : IsCoprime b N)
    (high : High11 N) (eq : Equation x y b N) :
    ∃ w : ℤ, (w=y ∨ w= -y) ∧ 27 ∣ w*(x+w) ∧ Six.Full (A x w).natAbs := by
  by_cases ha : 3 ∣ A x y
  · exact ⟨y,Or.inl rfl,selected hc hx ha hb high eq⟩
  have hy : ¬3 ∣ y := fun g => ha (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right g _) _)
  have ha' : ¬3 ∣ x+y := fun g => ha (dvd_mul_of_dvd_right g _)
  have hd := (mod_three hx hy).resolve_left ha'
  have hsub : 3 ∣ A x (-y) := dvd_mul_of_dvd_right (by simpa [sub_eq_add_neg] using hd : 3 ∣ x + -y) _
  refine ⟨-y,Or.inr rfl,selected hc.neg_right hx hsub hb high ?_⟩
  unfold Equation R at eq ⊢
  rw [show L x (-y) = -L x y by unfold L;ring,show n x (-y) = n x y by unfold n;ring,neg_sq]
  exact eq

theorem at_three (hc : IsCoprime x y) (hx : ¬3 ∣ x) (hb : IsCoprime b N)
    (high : High11 N) (eq : Equation x y b N) :
    27 ∣ y*(x^2-y^2) ∧ 27 ∣ L x y ∧ 3^5 ∣ (L x y)^2 := by
  obtain ⟨w,hw,hd,_⟩ := choose_sign hc hx hb high eq
  have ha : 27 ∣ y*(x^2-y^2) := by
    rcases hw with rfl|rfl
    · rw [show w*(x^2-w^2) = w*(x+w)*(x-w) by ring]
      exact dvd_mul_of_dvd_left hd _
    · rw [show y*(x^2-y^2) = -y*(x + -y)*(-(x+y)) by ring]
      exact dvd_mul_of_dvd_left hd _
  have hl : 27 ∣ L x y := by
    unfold L
    rw [mul_assoc x y]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _
  exact ⟨ha,hl,(by decide : (3:ℤ)^5 ∣ 27^2).trans (pow_dvd_pow_of_dvd hl 2)⟩

theorem impossible (height : HeightInput) (hc : Int.gcd x y = 1) (hx : ¬3 ∣ x)
    (hl : L x y ≠ 0) (hb : Int.gcd b N = 1)
    (high : High11 N) (eq : Equation x y b N) : False := by
  have co := Int.isCoprime_iff_gcd_eq_one.mpr hc
  obtain ⟨w,hw,hd,hf⟩ := choose_sign co hx (Int.isCoprime_iff_gcd_eq_one.mpr hb) high eq
  have hn : L x w ≠ 0 := by
    rcases hw with e|e
    · rwa [e]
    · rw [e,show L x (-y) = -L x y by unfold L;ring]
      exact neg_ne_zero.mpr hl
  rw [factor] at hn
  have cw : IsCoprime x w := by rcases hw with e|e <;> rw [e];exact co;exact co.neg_right
  refine apply_six (x:=x) (y:=w) (z:=x+w) height rfl cw (mul_ne_zero_iff.mp hn).1 ?_ hf
  rw [mul_assoc]
  exact dvd_mul_of_dvd_right hd _

end L36
end SFC3.Links
