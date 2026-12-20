import LinkCore

namespace SFC3.Links.Seven

def U (m n : ℤ) := m*n*(m-n)
def Q (m n : ℤ) := m^3-8*m^2*n+5*m*n^2+n^3
def P (m n : ℤ) := m^2-m*n+n^2
def g (m n : ℤ) := P m n*((Q m n)^2+245*Q m n*U m n+2401*(U m n)^2)
def Equation (m n b c : ℤ) :=
  1728*b^3*U m n*(Q m n)^7 = (g m n)^3*c^7

variable {m n b c : ℤ} {p : ℕ}

theorem identity (m n : ℤ) :
    (P m n)^3 = (Q m n)^2 + 13*Q m n*U m n + 49*(U m n)^2 := by
  unfold P Q U
  ring

theorem units (hp : p.Prime) (hc : IsCoprime m n) (hu : (p:ℤ) ∣ U m n) :
    IsCoprime (p:ℤ) (Q m n) ∧ IsCoprime (p:ℤ) (g m n) := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hu
  have hq : (Q m n:ZMod p) ≠ 0 := by
    unfold Q
    unfold U at h0
    push_cast at h0 ⊢
    rcases mul_eq_zero.mp h0 with h|h
    · rcases mul_eq_zero.mp h with hm|hn
      · simp [hm,not_both hc hm]
      · simp [hn,not_both hc.symm hn]
    · have hn : (n:ZMod p) ≠ 0 := by
        intro e
        exact not_both hc.symm e (by simpa [e] using h)
      rw [sub_eq_zero.mp h]
      convert neg_ne_zero.mpr (pow_ne_zero 3 hn) using 1
      ring
  have hP : (P m n:ZMod p) ≠ 0 := by
    have he := congrArg (fun x : ℤ => (x:ZMod p)) (identity m n)
    push_cast at he
    intro h
    simp [h0,h] at he
    exact pow_ne_zero 2 hq he.symm
  refine ⟨unit_of_cast hp hq,unit_of_cast hp ?_⟩
  unfold g
  push_cast
  simp [h0,hP,hq]

theorem Q_three (hc : IsCoprime m n) : IsCoprime 3 (Q m n) := by
  by_cases hu : 3 ∣ U m n
  · exact (units (by decide : Nat.Prime 3) hc hu).1
  have hm : ¬3 ∣ m := fun e => hu (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e n) _)
  have hn : ¬3 ∣ n := fun e => hu (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e m) _)
  have hd : ¬3 ∣ m-n := fun e => hu (dvd_mul_of_dvd_right e _)
  have hs := (mod_three hm hn).resolve_right hd
  have hz : 3 ∣ Q m n+13*n^3 := by
    rw [show Q m n+13*n^3 = (m+n)*(m^2-9*m*n+14*n^2) by unfold Q;ring]
    exact dvd_mul_of_dvd_left hs _
  apply avoid (by decide : Nat.Prime 3)
  intro e
  have h3 : 3 ∣ n^3 := by omega
  exact hn ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).dvd_of_dvd_pow h3)

theorem clear (hq : IsCoprime (p:ℤ) (Q m n)) (hc : (p:ℤ) ∣ c)
    (hb : IsCoprime b c) (eq : Equation m n b c) : (p:ℤ)^7 ∣ 1728*U m n := by
  have hu : IsCoprime (p:ℤ) (b^3*(Q m n)^7) :=
    (other_unit hb.symm hc).pow_right.mul_right hq.pow_right
  apply peel hu
  rw [show b^3*(Q m n)^7*(1728*U m n) = 1728*b^3*U m n*(Q m n)^7 by ring,eq]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hc 7) _

theorem at_three (hc : IsCoprime m n) (h3 : 3 ∣ c)
    (hb : IsCoprime b c) (eq : Equation m n b c) : 3^4 ∣ U m n := by
  have hd := clear (p:=3) (Q_three hc) h3 hb eq
  change (3:ℤ)^7 ∣ 1728*U m n at hd
  rw [show 7 = 3+4 from rfl,pow_add,show (1728:ℤ) = 3^3 * 64 by decide,mul_assoc] at hd
  have he := (mul_dvd_mul_iff_left (by decide : (3:ℤ)^3 ≠ 0)).mp hd
  exact peel (p:=3) (avoid (by decide) (by decide)) he

theorem large (hp : p.Prime) (h5 : 5 ≤ p) (hc : IsCoprime m n)
    (hu : (p:ℤ) ∣ U m n) (hb : IsCoprime b c) (eq : Equation m n b c) :
    (p:ℤ) ∣ c ∧ ¬ (p:ℤ) ∣ b ∧ (p:ℤ)^7 ∣ U m n := by
  obtain ⟨hq,hg⟩ := units hp hc hu
  have he : (p:ℤ) ∣ c := by
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=7)
    apply (hg.pow_right (n:=3)).dvd_of_dvd_mul_left
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu _) _
  have h2 : IsCoprime (p:ℤ) 2 := avoid hp (by
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))
  have h3 : IsCoprime (p:ℤ) 3 := avoid hp (by
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p))
  have h0 : IsCoprime (p:ℤ) 1728 := by
    rw [show (1728:ℤ) = 2^6*3^3 by decide]
    exact h2.pow_right.mul_right h3.pow_right
  exact ⟨he,unit_ne hp (other_unit hb.symm he),peel h0 (clear hq he hb eq)⟩

theorem impossible (height : HeightInput) (co : Int.gcd m n = 1)
    (hu : U m n ≠ 0) (bc : Int.gcd b c = 1) (h3 : 3 ∣ c) (eq : Equation m n b c) : False := by
  have hc := Int.isCoprime_iff_gcd_eq_one.mpr co
  have hb := Int.isCoprime_iff_gcd_eq_one.mpr bc
  have hsum : IsCoprime n (m-n) := by
    obtain ⟨r,s,e⟩ := hc
    exact ⟨r+s,r,by linear_combination e⟩
  have e : n*(m-n)*m = U m n := by unfold U;ring
  refine apply_six (x:=n) (y:=m-n) (z:=m) height (by ring) hsum (by rwa [e]) ?_ ?_
  · rw [e]
    exact (by decide : (27:ℤ) ∣ 3^4).trans (at_three hc h3 hb eq)
  · rw [e]
    apply to_full
    intro p hp h5 hd
    exact (pow_dvd_pow (p:ℤ) (by decide : 6 ≤ 7)).trans (large hp h5 hc hd hb eq).2.2

end SFC3.Links.Seven
