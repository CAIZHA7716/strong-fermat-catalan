import MordellSquare

/- Replace an abscissa x by b/x if 3 divides its reduced numerator.
   Both the curve condition and x + a + b/x are unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace FC.Mordell

variable {x y : ℚ} {a b k : ℤ}

theorem den_not_three (h : (3:ℤ)∣x.num) : ¬(3:ℤ)∣x.den := by
  intro he
  obtain ⟨u,v,hg⟩ := reduced x
  have hd := dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_of_dvd_right he v)
  rw [hg] at hd
  omega

theorem product_clean (hb : b=3 ∨ b= -3) (hxy : x*y=b) (hx : ¬ clean x) : clean y := by
  intro hy
  have hx' : (3:ℤ) ∣ x.num := not_not.mp hx
  have h1 := den_not_three hx'
  have h2 := den_not_three hy
  have hm : x.num*y.num=b*(x.den:ℤ)*y.den := by
    have he : (x.num:ℚ)*y.num=(b:ℚ)*x.den*y.den := by
      rw [← coord,← coord,← hxy]
      ring
    exact_mod_cast he
  obtain ⟨u,hu⟩ := hx'
  obtain ⟨v,hv⟩ := hy
  rw [hu,hv] at hm
  have hd : (3:ℤ) ∣ (x.den:ℤ)*y.den := by
    rcases hb with rfl|rfl
    · exact ⟨u*v,by linarith⟩
    · exact ⟨-(u*v),by linarith⟩
  exact (Int.Prime.dvd_mul' Nat.prime_three hd).elim h1 h2

theorem normalize (h : curve a b x) (hx : x≠0) (hb : b=3 ∨ b= -3) :
    ∃ z : ℚ, clean z ∧ curve a b z ∧ (z=x ∨ x*z=b) := by
  by_cases hc : clean x
  · exact ⟨x,hc,h,Or.inl rfl⟩
  have hb' : (b:ℚ)≠0 := by rcases hb with rfl|rfl <;> norm_num
  have he : x*((b:ℚ)/x)=b := by field_simp
  refine ⟨b/x,product_clean hb he hc,?_,Or.inr he⟩
  obtain ⟨y,hy⟩ := h
  refine ⟨b*y/x^2,?_⟩
  rw [div_pow,mul_pow,hy]
  field_simp
  ring

theorem normalize_back (h : curve a b y) (hy : y≠0) (hb : b=3 ∨ b= -3)
    (he : y^2+a*y+b=k*x*y) :
    ∃ z : ℚ, clean z ∧ curve a b z ∧ z^2+a*z+b=k*x*z := by
  obtain ⟨z,hz,hc,hz'⟩ := normalize h hy hb
  refine ⟨z,hz,hc,?_⟩
  rcases hz' with rfl|hr
  · exact he
  apply mul_left_cancel₀ hy
  linear_combination z*he+(z-y)*hr

theorem integral_relation (he : y^2+a*y+b=k*x*y) :
    (x.den:ℤ)*quad a b y.num y.den=k*x.num*(y.num*(y.den:ℤ)) := by
  have hm : (x.den:ℚ)*((y.num:ℚ)^2+a*y.num*y.den+b*y.den^2)=
      k*(x.num:ℚ)*(y.num*(y.den:ℚ)) := by
    rw [← coord y,← coord x]
    linear_combination (x.den:ℚ)*y.den^2*he
  unfold quad
  exact_mod_cast hm

theorem decrease (hy : clean y) (hb : b=3 ∨ b= -3)
    (he : y^2+a*y+b=k*x*y) :
    y.den ≤ x.den ∧ (x.den=y.den → y.num.natAbs=1) := by
  have h := integral_relation he
  have hd : y.num*(y.den:ℤ) ∣ (x.den:ℤ) :=
    (cop_quad a (reduced y) hy hb).dvd_of_dvd_mul_right ⟨k*x.num,h.trans (mul_comm _ _)⟩
  have hd' : y.num.natAbs*y.den ∣ x.den := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hd
  have h1 := Nat.le_of_dvd x.den_pos hd'
  have h2 : 0<y.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hy.nz)
  refine ⟨(Nat.le_mul_of_pos_left _ h2).trans h1,?_⟩
  intro hd
  rw [hd] at h1
  have := Nat.le_of_mul_le_mul_right (h1.trans_eq (one_mul _).symm) y.den_pos
  omega

end FC.Mordell
#print axioms FC.Mordell.decrease
#print axioms FC.Mordell.normalize_back
