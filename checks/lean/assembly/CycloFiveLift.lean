import MordellNormalize

/-! Descent through a pair of curves with b=125. If 5 divides the
reduced numerator of a nonzero abscissa, it divides it at least twice.
Thus inversion in 125 normalizes the numerator at 5. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace FC.CycloFive
open Mordell
variable {x y : ℚ} {p q a k : ℤ}

def free (x : ℚ) := ¬ (5:ℤ)∣x.num

theorem free.nz (hx : free x) : x≠0 := by
  intro h;exact hx (by simp [h])

theorem cleared (h : curve a 125 x) : ∃ w : ℤ,
    x.num*(x.den:ℤ)*quad a 125 x.num x.den=w^2 := by
  obtain ⟨y,he⟩ := h
  have hsq : IsSquare (x.num*(x.den:ℤ)*quad a 125 x.num x.den) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨y*x.den^2,?_⟩
    unfold quad
    push_cast
    rw [← coord x,← sq,mul_pow y,he]
    ring
  simpa only [IsSquare,←sq] using hsq

theorem den_unit (h : (5:ℤ)∣x.num) : ¬ (5:ℤ)∣x.den := by
  intro he
  obtain ⟨u,v,hg⟩ := reduced x
  have hd := dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_of_dvd_right he v)
  rw [hg] at hd
  omega

theorem double_five (h : curve a 125 x) (ha : 25∣a) (hx : (5:ℤ)∣x.num) :
    (25:ℤ)∣x.num := by
  have hd := den_unit hx
  obtain ⟨w,hw⟩ := cleared h
  obtain ⟨t,ht⟩ := hx
  obtain ⟨j,rfl⟩ := ha
  let q : ℤ := x.den
  let f : ℤ := t^2+5*j*t*q+5*q^2
  have h1 : w^2=125*(t*q*f) := by
    rw [←hw,ht];unfold f q quad;ring
  have five {i j : ℤ} (h : (5:ℤ)∣i*j) : (5:ℤ)∣i ∨ (5:ℤ)∣j := Int.Prime.dvd_mul' (show Nat.Prime 5 by decide) h
  obtain ⟨u,hu⟩ : (5:ℤ)∣w := by
    have : (5:ℤ)∣w*w := ⟨25*(t*q*f),by linarith only [h1]⟩
    exact (five this).elim id id
  rw [hu] at h1
  obtain ⟨v,hv⟩ : (5:ℤ)∣u := by
    have : (5:ℤ)∣u*u := ⟨t*q*f,by linarith only [h1]⟩
    exact (five this).elim id id
  rw [hv] at h1
  have h2 : (5:ℤ)∣t*q*f := ⟨v^2,by linarith only [h1]⟩
  have h3 : (5:ℤ)∣t := by
    rcases five h2 with htq|hf
    · exact (five htq).resolve_right hd
    have h4 : (5:ℤ)∣t*t := by
      have he : f=t*t+5*(j*t*q+q^2) := by unfold f;ring
      rw [he] at hf
      exact (dvd_add_left (dvd_mul_right _ _)).mp hf
    exact (five h4).elim id id
  omega

theorem normalize (h : curve a 125 x) (ha : 25∣a) (hx : x≠0) :
    ∃ z : ℚ, free z ∧ curve a 125 z ∧ (z=x ∨ x*z=125) := by
  by_cases hc : free x
  · exact ⟨x,hc,h,Or.inl rfl⟩
  let y := 125/x
  have he : x*y=125 := by unfold y;field_simp
  have hy : curve a 125 y := by
    obtain ⟨w,hw⟩ := h
    refine ⟨125*w/x^2,?_⟩
    unfold y
    push_cast at hw ⊢
    rw [div_pow,mul_pow,hw]
    field_simp
    ring
  refine ⟨y,?_,hy,Or.inr he⟩
  intro he'
  have hx' : (5:ℤ)∣x.num := not_not.mp hc
  have h1 := den_unit hx'
  have h2 := den_unit he'
  have hm : x.num*y.num=125*(x.den:ℤ)*y.den := by
    have ht : (x.num:ℚ)*y.num=125*(x.den:ℚ)*y.den := by
      rw [←coord,←coord,←he];ring
    exact_mod_cast ht
  obtain ⟨u,hu⟩ := double_five h ha hx'
  obtain ⟨v,hv⟩ := double_five hy ha he'
  rw [hu,hv] at hm
  have hd : (5:ℤ)∣(x.den:ℤ)*y.den := ⟨u*v,by linarith only [hm]⟩
  exact (Int.Prime.dvd_mul' (by decide : Nat.Prime 5) hd).elim h1 h2

theorem normalize_back (h : curve a 125 y) (ha : 25∣a) (hy : y≠0)
    (he : y^2+a*y+125=k*x*y) :
    ∃ z : ℚ, free z ∧ curve a 125 z ∧ z^2+a*z+125=k*x*z := by
  obtain ⟨z,hz,hc,hz'⟩ := normalize h ha hy
  refine ⟨z,hz,hc,?_⟩
  rcases hz' with rfl|hr
  · exact he
  apply mul_left_cancel₀ hy
  linear_combination z*he+(z-y)*hr

theorem cop_quad (a : ℤ) (h : IsCoprime p q) (hp : ¬(5:ℤ)∣p) :
    IsCoprime (p*q) (quad a 125 p q) := by
  have hi : Nat.Coprime p.natAbs 5 := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
    (by rw [← Int.natCast_dvd]; exact hp)).symm
  have hp5 : IsCoprime p 125 := by
    rw [Int.isCoprime_iff_nat_coprime];exact hi.pow_right 3
  apply IsCoprime.mul_left
  · rw [show quad a 125 p q = 125*(q*q)+p*(p+a*q) by unfold quad;ring]
    exact (hp5.mul_right (h.mul_right h)).add_mul_left_right _
  · rw [show quad a 125 p q = p*p+q*(a*p+125*q) by unfold quad;ring]
    exact (h.symm.mul_right h.symm).add_mul_left_right _

theorem decrease (hy : free y) (he : y^2+a*y+125=k*x*y) :
    y.den ≤ x.den ∧ (x.den=y.den → y.num.natAbs=1) := by
  have h := integral_relation (x:=x) (y:=y) (b:=125) (a:=a) (k:=k) (by push_cast;exact he)
  have hd : y.num*(y.den:ℤ) ∣ (x.den:ℤ) :=
    (cop_quad a (reduced y) hy).dvd_of_dvd_mul_right ⟨k*x.num,h.trans (mul_comm _ _)⟩
  have hd' : y.num.natAbs*y.den ∣ x.den := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hd
  have h1 := Nat.le_of_dvd x.den_pos hd'
  have h2 : 0<y.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hy.nz)
  refine ⟨(Nat.le_mul_of_pos_left _ h2).trans h1,?_⟩
  intro hd
  rw [hd] at h1
  have := Nat.le_of_mul_le_mul_right (h1.trans_eq (one_mul _).symm) y.den_pos
  omega

end FC.CycloFive
#print axioms FC.CycloFive.normalize_back
#print axioms FC.CycloFive.decrease
