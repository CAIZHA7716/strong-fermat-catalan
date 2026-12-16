import MordellNormalize

/- Rational points move in both directions. The choice of inverse
   does not require a group law, a rank computation or a torsion bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace FC.Mordell

abbrev E (s : ℤ) := curve (3*s) 3
abbrev F (s : ℤ) := curve (-6*s) (-3)

variable {x z : ℚ} {a b s : ℤ}

theorem split_root (hx : clean x) (ha : 3∣a) (hb : b=3 ∨ b= -3) (h : curve a b x) :
    ∃ r v : ℚ, x=r^2 ∧ v^2=x^2+a*x+b := by
  obtain ⟨r,hr⟩ := hx.square ha hb h
  obtain ⟨y,hy⟩ := h
  refine ⟨r,y/r,hr,?_⟩
  rw [div_pow,← hr,hy,mul_div_cancel_left₀ _ hx.nz]

theorem liftE (hs : s=1 ∨ s= -1) (hx : clean x) (h : E s x) :
    ∃ z : ℚ, clean z ∧ F s z ∧ z^2+((-6*s:ℤ):ℚ)*z+((-3:ℤ):ℚ)=(4:ℤ)*x*z := by
  obtain ⟨r,v,hr,hv⟩ := split_root hx (dvd_mul_right _ _) (Or.inl rfl) h
  let t : ℚ := 2*x+3*s+2*v
  have he : t^2+((-6*s:ℤ):ℚ)*t+((-3:ℤ):ℚ)=(4:ℤ)*x*t := by
    unfold t
    rcases hs with rfl|rfl <;> norm_num at hv ⊢ <;> linear_combination 4*hv
  have ht : t≠0 := by intro hz;norm_num [hz] at he
  have hf : F s t := by
    refine ⟨2*r*t,?_⟩
    rw [he,hr]
    push_cast
    ring
  exact normalize_back hf ht (Or.inr rfl) he

theorem liftF (hs : s=1 ∨ s= -1) (hx : clean x) (h : F s x) :
    ∃ z : ℚ, clean z ∧ E s z ∧ z^2+((3*s:ℤ):ℚ)*z+((3:ℤ):ℚ)=(1:ℤ)*x*z := by
  obtain ⟨r,v,hr,hv⟩ := split_root hx (by exact ⟨-2*s,by ring⟩) (Or.inr rfl) h
  let t : ℚ := (x-3*s+v)/2
  have he : t^2+((3*s:ℤ):ℚ)*t+((3:ℤ):ℚ)=(1:ℤ)*x*t := by
    unfold t
    rcases hs with rfl|rfl <;> norm_num at hv ⊢ <;> linear_combination hv/4
  have ht : t≠0 := by intro hz;norm_num [hz] at he
  have hf : E s t := by
    refine ⟨r*t,?_⟩
    rw [he,hr]
    push_cast
    ring
  exact normalize_back hf ht (Or.inl rfl) he

theorem clean.positive (hx : clean x) (ha : 3∣a) (hb : b=3 ∨ b= -3) (h : curve a b x) :
    0<x.num := by
  obtain ⟨r,hr⟩ := hx.square ha hb h
  have hp : 0<x := lt_of_le_of_ne (hr.symm ▸ sq_nonneg r) hx.nz.symm
  have hd : 0<(x.den:ℚ) := by exact_mod_cast x.den_pos
  have hh := mul_pos hp hd
  rw [coord] at hh
  exact_mod_cast hh

theorem terminal (hs : s=1 ∨ s= -1) (hx : clean x) (h : E s x)
    (hz : clean z) (hf : F s z)
    (he : z^2+((-6*s:ℤ):ℚ)*z+((-3:ℤ):ℚ)=(4:ℤ)*x*z)
    (hd : x.den=z.den) : s= -1 ∧ x=1 := by
  have hn := (decrease hz (Or.inr rfl) he).2 hd
  have h1 := hx.positive (dvd_mul_right _ _) (Or.inl rfl) h
  have h2 := hz.positive (by exact ⟨-2*s,by ring⟩) (Or.inr rfl) hf
  have hn' : z.num=1 := by omega
  have hm := integral_relation he
  rw [← hd,hn'] at hm
  have hd' : (0:ℤ)<x.den := by exact_mod_cast x.den_pos
  have hx' : quad (-6*s) (-3) 1 x.den=4*x.num := by
    apply mul_left_cancel₀ hd'.ne'
    rw [hm]
    ring
  unfold quad at hx'
  obtain ⟨hh,hd1,hx1⟩ : s= -1 ∧ (x.den:ℤ)=1 ∧ x.num=1 := by
    rcases hs with rfl|rfl
    · nlinarith
    refine ⟨rfl,?_⟩
    by_cases hq : (x.den:ℤ)=1
    · rw [hq] at hx'
      norm_num at hx'
      omega
    have hq' : (x.den:ℤ)-1≠0 := sub_ne_zero.mpr hq
    nlinarith only [sq_pos_of_ne_zero hq',hx',show 1≤x.num by omega]
  refine ⟨hh,?_⟩
  have hd1' : x.den=1 := by omega
  simpa [hd1',hx1] using x.num_div_den.symm

end FC.Mordell
#print axioms FC.Mordell.liftE
#print axioms FC.Mordell.liftF
#print axioms FC.Mordell.terminal
