import CycloFiveExtract

/- Quadratic lifts for the common quartic. Denominator divisibility is
   applied to the positive definite form p²+5q² before taking a maximum. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SFC5
open FC.Mordell FC.CycloFive

def H (x : ℚ) : ℤ := max |x.num| (x.den:ℤ)
def W (x : ℚ) : ℤ := x.num^2 + 5*(x.den:ℤ)^2

structure Good (x : ℚ) : Prop where
  pos : 0 < x
  root : ∃ u : ℚ, x = u^2
  aux : ∃ v : ℚ, v^2 = x^2 + 10*x + 5

theorem Hpos (x : ℚ) : 0 < H x :=
  lt_of_lt_of_le (by exact_mod_cast x.den_pos) (le_max_right _ _)

theorem Hsq (x : ℚ) : H (x^2) = (H x)^2 := by
  unfold H
  rw [Rat.num_pow, Rat.den_pow, Nat.cast_pow, abs_of_nonneg (sq_nonneg _)]
  rcases le_total |x.num| (x.den:ℤ) with h|h
  · have t := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at t
    rw [max_eq_right h, max_eq_right t]
  · have t := pow_le_pow_left₀ (Int.natCast_nonneg _) h 2
    rw [sq_abs] at t
    rw [max_eq_left h, max_eq_left t, sq_abs]

theorem Hneg (x : ℚ) : H (-x) = H x := by simp [H]

theorem HW (x : ℚ) : (H x)^2 ≤ W x := by
  unfold H W
  rcases max_choice |x.num| (x.den:ℤ) with h|h
  · rw [h,sq_abs]; linarith [sq_nonneg (x.den:ℤ)]
  · rw [h]; linarith [sq_nonneg (x.den:ℤ),sq_nonneg x.num]

variable {x y r s : ℚ} {a k p q : ℤ}

theorem cop5 (a : ℤ) (h : IsCoprime p q) (hp : ¬(5:ℤ) ∣ p) :
    IsCoprime (p*q) (quad a 5 p q) := by
  have h5 : IsCoprime p 5 := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
      (by rw [←Int.natCast_dvd]; exact hp)).symm
  apply IsCoprime.mul_left
  · rw [show quad a 5 p q = 5*(q*q)+p*(p+a*q) by unfold quad;ring]
    exact (h5.mul_right (h.mul_right h)).add_mul_left_right _
  · rw [show quad a 5 p q = p*p+q*(a*p+5*q) by unfold quad;ring]
    exact (h.symm.mul_right h.symm).add_mul_left_right _

theorem cleaned (hx : x ≠ 0) (he : x^2+a*x+5=k*y*x) (hc : curve a 5 x) :
    ∃ z : ℚ, free z ∧ z^2+a*z+5=k*y*z ∧ curve a 5 z := by
  by_cases hf : free x
  · exact ⟨x,hf,he,hc⟩
  let z := 5/x
  have h : x*z=5 := by unfold z;field_simp
  refine ⟨z,?_,?_,?_⟩
  · intro hd
    have hp : (5:ℤ) ∣ x.num := not_not.mp hf
    have h1 := den_unit hp
    have h2 := den_unit hd
    have hm : x.num*z.num=5*(x.den:ℤ)*z.den := by
      have ht : (x.num:ℚ)*z.num=5*(x.den:ℚ)*z.den := by
        rw [←coord,←coord,←h];ring
      exact_mod_cast ht
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hd
    rw [hu,hv] at hm
    have he' : (5:ℤ) ∣ (x.den:ℤ)*z.den := ⟨u*v,by linarith only [hm]⟩
    exact (Int.Prime.dvd_mul' (by decide : Nat.Prime 5) he').elim h1 h2
  · apply mul_left_cancel₀ hx
    linear_combination z*he + (z-x)*h
  · obtain ⟨w,hw⟩ := hc
    refine ⟨5*w/x^2,?_⟩
    unfold z
    push_cast at hw ⊢
    rw [div_pow,mul_pow,hw]; field_simp; ring

theorem signed_root (hx : free x) (hc : curve a 5 x) :
    ∃ u : ℚ, x = u^2 ∨ x = -u^2 := by
  have hs : IsSquare (x.num*(x.den:ℤ)*quad a 5 x.num x.den) := by
    apply Rat.isSquare_intCast_iff.mp
    obtain ⟨y,he⟩ := hc
    refine ⟨y*x.den^2,?_⟩
    unfold quad
    push_cast
    rw [←coord x, ←sq, mul_pow y, he]; push_cast; ring
  obtain ⟨w,hw⟩ := hs
  rw [←sq] at hw
  obtain ⟨u,hu|hu⟩ := Int.sq_of_isCoprime (cop5 a (reduced x) hx) hw
  · have he : (x.num:ℚ)*x.den=(u:ℚ)^2 := by exact_mod_cast hu
    refine ⟨u/x.den,Or.inl ?_⟩
    rw [div_pow,←he,←coord]; have hn : (x.den : ℚ) ≠ 0 := by positivity
    field_simp
  · have he : (x.num:ℚ)*x.den=-(u:ℚ)^2 := by exact_mod_cast hu
    refine ⟨u/x.den,Or.inr ?_⟩
    have hh : (u:ℚ)^2= -(x.num*x.den:ℚ) := by linarith only [he]
    rw [div_pow,hh,←coord]; have hn : (x.den : ℚ) ≠ 0 := by positivity
    field_simp

theorem weighted (hy : free y) (he : y^2+a*y+5=k*x*y) :
    W y ≤ |k*x.num-a*(x.den:ℤ)| := by
  have hr := integral_relation (x:=x) (y:=y) (b:=5) (a:=a) (k:=k) (by push_cast;exact he)
  have hd : y.num*(y.den:ℤ) ∣ (x.den:ℤ) :=
    (cop5 a (reduced y) hy).dvd_of_dvd_mul_right ⟨k*x.num,hr.trans (mul_comm _ _)⟩
  obtain ⟨m,hm⟩ := hd
  have hp : 0 < (x.den:ℤ) := by exact_mod_cast x.den_pos
  have hn : m ≠ 0 := by intro h; rw [h,mul_zero] at hm;omega
  have hq : y.num*(y.den:ℤ) ≠ 0 := by intro h;rw [h,zero_mul] at hm;omega
  have eq : m*W y=k*x.num-a*(x.den:ℤ) := by
    unfold W
    unfold quad at hr
    rw [hm] at hr ⊢
    apply mul_left_cancel₀ hq
    linear_combination hr
  rw [←eq,abs_mul]
  exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) (by have := abs_pos.mpr hn;omega))

def Double (x r : ℚ) : Prop :=
  4*x*r*(r^2+10*r+5) = (r^2-5)^2 ∧ r*(r^2+10*r+5) ≠ 0

theorem two_steps (hx : Good x) :
    ∃ r : ℚ, Double x r ∧ free r ∧ curve 10 5 r ∧ W r ^ 2 ≤ 120 * H x := by
  obtain ⟨z,hz⟩ := hx.aux
  obtain ⟨u,hu⟩ := hx.root
  let y := (x+5+z)/2
  have he : y^2+((-5:ℤ):ℚ)*y+5=(1:ℤ)*x*y := by
    unfold y;norm_num;linear_combination hz/4
  have hny : y≠0 := by intro h;norm_num [h] at he
  have hcy : curve (-5) 5 y := by
    refine ⟨u*y,?_⟩
    norm_num at he ⊢
    rw [he,hu];ring
  obtain ⟨s,hs,h1,hcs⟩ := cleaned hny he hcy
  have hw1 := weighted hs h1
  norm_num at h1 hw1
  have hspos : 0 < s := by
    by_contra! hn
    nlinarith only [hn,h1,sq_nonneg s,mul_nonpos_of_nonneg_of_nonpos hx.pos.le hn]
  obtain ⟨v,hv|hv⟩ := signed_root hs hcs
  case inr => nlinarith [sq_nonneg v]
  let y' := 2*s-5+2*u*v
  have he' : y'^2+((10:ℤ):ℚ)*y'+5=(4:ℤ)*s*y' := by
    unfold y';norm_num
    rw [hu,hv] at h1
    rw [hv]
    linear_combination -4*h1
  have hny' : y' ≠ 0 := by intro h;norm_num [h] at he'
  have hcy' : curve 10 5 y' := by
    refine ⟨2*v*y',?_⟩
    norm_num at he' ⊢
    rw [he',hv];ring
  obtain ⟨r,hr,h2,hcr⟩ := cleaned hny' he' hcy'
  have hw2 := weighted hr h2
  norm_num at h2 hw2
  refine ⟨r,⟨?_,?_⟩,hr,hcr,?_⟩
  · linear_combination -16*r^2*h1+(-r^2-4*s*r+10*r+4*x*r-5)*h2
  · rw [h2]
    exact mul_ne_zero hr.nz (mul_ne_zero (mul_ne_zero (by norm_num) hs.nz) hr.nz)
  · have wh : W s ≤ 6*H x := by
      apply hw1.trans
      rw [abs_le]
      unfold H
      have := le_abs_self x.num
      have := neg_le_abs x.num
      omega
    have ww : (W r)^2 ≤ 20 * W s := by
      apply le_trans (pow_le_pow_left₀ (by unfold W;positivity) hw2 2)
      rw [sq_abs];unfold W
      have hp : 0 < s.num := Rat.num_pos.mpr hspos
      nlinarith only [sq_nonneg s.num, mul_nonneg hp.le (Int.natCast_nonneg s.den)]
    linarith only [wh,ww]

end SFC5
#print axioms SFC5.two_steps
