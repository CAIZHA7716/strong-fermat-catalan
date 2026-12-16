import CycloFiveDescent

/-! A single factorization handles the twists 1 and 3, with either sign
on the fifth powers. The quotient multiplying Φ may be any divisor of
x-y. The descent enters only when x and y are congruent modulo 5. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace FC.CycloFive
variable {x y u k : ℤ}

theorem difference (x y : ℤ) : (x-y)*phi x y=x^5-y^5 := by unfold phi;ring

theorem pos (h : x≠y) : 0<phi x y := by
  have h₀ : 0<(x-y)^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h))
  have ht : 16*phi x y=5*(x+y)^4+10*((x+y)*(x-y))^2+(x-y)^4 := by unfold phi;ring
  linarith only [ht,h₀,sq_nonneg ((x+y)*(x-y)),sq_nonneg ((x+y)^2)]

theorem shifted (h : IsCoprime x y) : IsCoprime (x-y) y := by
  simpa [sub_eq_add_neg] using h.add_mul_right_left (-1)

theorem out {v d : ℤ} (h : IsCoprime d v) (hp : 0<v) (he : d*v=u^2) :
    ∃ w : ℤ, v=w^2 := by
  rw [mul_comm] at he
  obtain ⟨w,hw|hw⟩ := Int.sq_of_isCoprime h.symm he
  · exact ⟨w,hw⟩
  linarith only [hp,hw,sq_nonneg w]

theorem excludes_five (h : IsCoprime x y) (hn : x≠y) (hk : k∣x-y)
    (he : k*phi x y=u^2) : ¬5∣x-y := by
  intro hd
  have hg := shifted h
  have hs : x+y≠0 := by
    intro h₀
    have hy : (5:ℤ)∣y := by omega
    obtain ⟨m,n,h₁⟩ := hg
    have h₂ := dvd_add (dvd_mul_of_dvd_right hd m) (dvd_mul_of_dvd_right hy n)
    rw [h₁] at h₂
    omega
  obtain ⟨f,hf⟩ := hd
  let v := y^4+(x-y)*(2*y^3+2*y^2*(x-y)+y*(x-y)^2+f*(x-y)^2)
  have hq : phi x y=5*v := by
    unfold v phi
    linear_combination (x-y)^3*hf
  have hv : IsCoprime (x-y) v := (hg.pow_right (n:=4)).add_mul_left_right _
  have hu : IsCoprime (k*5) v :=
    (hv.of_isCoprime_of_dvd_left hk).mul_left (hv.of_isCoprime_of_dvd_left ⟨f,hf⟩)
  rw [hq,←mul_assoc] at he
  obtain ⟨w,hw⟩ := out hu (by linarith only [hq,pos hn]) he
  exact quartic (w:=w) hs hn (by rw [hq,hw])

theorem extract (h : IsCoprime x y) (hn : x≠y) (hk : k∣x-y) (he : k*phi x y=u^2) :
    ∃ w : ℤ, phi x y=w^2 := by
  have h₅ : IsCoprime (x-y) (5:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
      (by rw [←Int.natCast_dvd]; exact excludes_five h hn hk he)).symm
  have hg : IsCoprime (x-y) (phi x y) := by
    rw [show phi x y=5*y^4+(x-y)*(x^3+2*x^2*y+3*x*y^2+4*y^3) by unfold phi;ring]
    exact (h₅.mul_right (shifted h).pow_right).add_mul_left_right _
  exact out (hg.of_isCoprime_of_dvd_left hk) (pos hn) he

theorem mod_three (x : ℤ) : x^5 ≡ x [ZMOD 3] ∧ (x^2%3=0 ∨ x^2%3=1) ∧
    (¬3∣x → x^4%3=1) := by
  have hx : x ≡ x%3 [ZMOD 3] := by unfold Int.ModEq;simp
  have hl : 0≤x%3 := by omega
  have hu : x%3<3 := by omega
  rw [Int.dvd_iff_emod_eq_zero]
  unfold Int.ModEq
  rw [show x^5%3=(x%3)^5%3 from hx.pow 5,show x^2%3=(x%3)^2%3 from hx.pow 2,
      show x^4%3=(x%3)^4%3 from hx.pow 4]
  generalize h : x%3=r at hl hu ⊢
  interval_cases r <;> decide

theorem excludes_three (h : IsCoprime x y) (hn : x≠y) (hk : k∣x-y)
    (he : k*phi x y=u^2) : ¬3∣x-y := by
  intro hd
  obtain ⟨w,hw⟩ := extract h hn hk he
  have hy : ¬3∣y := by
    intro hy
    obtain ⟨m,n,h₁⟩ := shifted h
    have h₂ := dvd_add (dvd_mul_of_dvd_right hd m) (dvd_mul_of_dvd_right hy n)
    rw [h₁] at h₂
    omega
  have ht : 3∣phi x y-5*y^4 := by
    rw [show phi x y-5*y^4=(x-y)*(x^3+2*x^2*y+3*x*y^2+4*y^3) by unfold phi;ring]
    exact dvd_mul_of_dvd_left hd _
  rw [hw] at ht
  have hy₄ := (mod_three y).2.2 hy
  have hw₂ := (mod_three w).2.1
  omega

theorem no_twist (h : IsCoprime x y) (hu : u≠0) (he : x^5-y^5=3*u^2) : False := by
  have hn : x≠y := by
    rintro rfl
    have hu' := sq_pos_of_ne_zero hu
    omega
  have hs : 3∣x-y := Int.modEq_iff_dvd.mp ((mod_three y).1.symm.trans
    ((Int.modEq_iff_dvd.mpr (show 3∣x^5-y^5 from ⟨_,he⟩)).trans (mod_three x).1))
  obtain ⟨k,hk⟩ := hs
  have he' := (difference x y).trans he
  rw [hk,mul_assoc] at he'
  exact excludes_three h hn (show k∣x-y by rw [hk];exact dvd_mul_left _ _)
    (mul_left_cancel₀ (by decide : (3:ℤ)≠0) he') ⟨k,hk⟩

end FC.CycloFive
#print axioms FC.CycloFive.no_twist
