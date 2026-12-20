import FifthMatrix

/- The negative intermediate root gives two candidates for the signed
   square root of the predecessor. Compare their heights together. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace SFC5
open FC.Mordell FC.CycloFive

def Parent (t r : ℚ) : Prop :=
  r=t ∨ ∃ u v : ℚ, t=u^2 ∧ v^2=t^2+10*t+5 ∧ r=-((v-2*u)/(t+1))^2

variable {x a t r : ℚ}

theorem positive_parent (u : ℚ) (he : (1-a^2)*u^2-4*a*u+(5-a^2)=0)
    (hne : a^2 ≠ 5) : Good (u^2) ∧ Parent (u^2) (-a^2) := by
  have hp : u ≠ 0 := by
    intro h;rw [h] at he;apply hne;linarith only [he]
  let v := a*(u^2+1)+2*u
  have e : v^2=(u^2)^2+10*u^2+5 := by
    unfold v
    linear_combination -(u^2+1)*he
  refine ⟨⟨sq_pos_of_ne_zero hp,⟨u,rfl⟩,⟨v,e⟩⟩, Or.inr ⟨u,v,rfl,e,?_⟩⟩
  have h : (v-2*u)/(u^2+1)=a := by
    apply (div_eq_iff (by positivity)).mpr
    unfold v;ring
  rw [h]

theorem rational_pair (m n l : ℤ) (hA : n^2-m^2 ≠ 0)
    (hl : l^2= -m^4+10*m^2*n^2-5*n^4) :
    ∃ u : ℚ, ((n:ℚ)^2-m^2)*u^2-4*m*n*u+(5*n^2-m^2)=0 ∧
      H (u^2) ^ 2 ≤ 5*(m^4+5*n^4) := by
  let A := n^2-m^2
  let B := 2*m*n+l
  let C := 2*m*n-l
  let D := 5*n^2-m^2
  let u : ℚ := (B:ℚ)/A
  let v : ℚ := (C:ℚ)/A
  have hn : (A:ℚ) ≠ 0 := by exact_mod_cast hA
  have hb : (A:ℚ)*u = B := by unfold u;field_simp
  have hc : (A:ℚ)*v = C := by unfold v;field_simp
  have hd : (A:ℚ)*u*v = D := by
    rw [hb];unfold v
    field_simp
    have h : B*C=A*D := by unfold A B C D;linear_combination -hl
    exact_mod_cast h
  have hs : (A:ℚ)*(u+v)=4*m*n := by
    rw [mul_add,hb,hc];unfold B C;push_cast;ring
  obtain ⟨ha,hb',hc',hd'⟩ := four_bounds m n l hl
  rcases small_pair u v hA hb hc hd ha hb' hc' hd' with h|h
  · refine ⟨u,?_,h⟩
    unfold A at hs hd;unfold D at hd;push_cast at hs hd
    linear_combination u*hs - hd
  · refine ⟨v,?_,h⟩
    unfold A at hs hd;unfold D at hd;push_cast at hs hd
    linear_combination v*hs - hd

theorem negative_parent (h : Double x (-a^2)) (hx : x ≠ 1) (hn : a ≠ 0)
    (hc : curve 10 5 (-a^2)) :
    ∃ t : ℚ, Good t ∧ Parent t (-a^2) ∧ (H t)^2 ≤ 5 * W (-a^2) := by
  have ha : a^2 ≠ 1 := by
    intro e;apply hx;have h' := h.1; rw [e] at h';linarith only [h']
  have hd : a^2 ≠ 5 := by
    intro e;apply hx;have h' := h.1; rw [e] at h';linarith only [h']
  obtain ⟨y,hy⟩ := hc
  norm_num at hy
  have hy' : (y/a)^2= -a^4+10*a^2-5 := by
    rw [div_pow,div_eq_iff (pow_ne_zero 2 hn)]
    linear_combination hy
  let m := a.num
  let n := (a.den:ℤ)
  have he : (m:ℚ)=a*(n:ℚ) := by unfold m n;push_cast;exact (coord a).symm
  have hne : (n:ℚ) ≠ 0 := by unfold n;positivity
  have hs : IsSquare (-m^4+10*m^2*n^2-5*n^4) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨(y/a)*(n:ℚ)^2,?_⟩
    push_cast
    rw [he,←sq,mul_pow (y/a),hy'];ring
  obtain ⟨l,hl⟩ := hs
  rw [←sq] at hl
  have hA : n^2-m^2 ≠ 0 := by
    intro e
    have hh : (n:ℚ)^2-m^2=0 := by exact_mod_cast e
    rw [he] at hh
    apply ha
    apply mul_left_cancel₀ (pow_ne_zero 2 hne)
    linear_combination -hh
  obtain ⟨u,hu,hb⟩ := rational_pair m n l hA hl.symm
  rw [he] at hu
  have hq : (1-a^2)*u^2-4*a*u+(5-a^2)=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hne)
    linear_combination hu
  obtain ⟨hg,hp⟩ := positive_parent u hq hd
  refine ⟨u^2,hg,hp,?_⟩
  have e : W (-a^2)=m^4+5*n^4 := by
    simp [W,m,n,Rat.num_pow,Rat.den_pow];ring
  rw [e];exact hb

theorem predecessor (hx : Good x) (hn : x ≠ 1) :
    ∃ t r : ℚ, Good t ∧ Parent t r ∧ Double x r ∧ H t ^ 4 ≤ 3000*H x := by
  obtain ⟨r,h,hr,hc,hw⟩ := two_steps hx
  have hh : ∃ t : ℚ, Good t ∧ Parent t r ∧ H t ^ 2 ≤ 5*W r := by
    obtain ⟨u,hu|hu⟩ := signed_root hr hc
    · have un : u ≠ 0 := by intro hz;exact hr.nz (by simp [hu,hz])
      obtain ⟨y,hy⟩ := hc
      norm_num at hy
      have hp : 0 < r := by rw [hu];exact sq_pos_of_ne_zero un
      refine ⟨r,⟨hp,⟨u,hu⟩,⟨y/u,?_⟩⟩,Or.inl rfl,?_⟩
      · rw [div_pow,←hu,hy,mul_div_cancel_left₀ _ hr.nz]
      · linarith only [HW r,sq_nonneg (H r)]
    · subst r
      have un : u ≠ 0 := by intro hz;exact hr.nz (by simp [hz])
      exact negative_parent h hn un hc
  obtain ⟨t,ht,hp,hh⟩ := hh
  refine ⟨t,r,ht,hp,h,?_⟩
  have hq := pow_le_pow_left₀ (sq_nonneg _) hh 2
  linarith only [hq,hw]

theorem decreases (hx : Good x) (hb : 16 ≤ H x) :
    ∃ t r : ℚ, Good t ∧ Parent t r ∧ Double x r ∧ H t < H x := by
  have hn : x ≠ 1 := by intro h;subst x;norm_num [H] at hb
  obtain ⟨t,r,ht,hp,hd,hh⟩ := predecessor hx hn
  refine ⟨t,r,ht,hp,hd,?_⟩
  by_contra! h
  have h1 := pow_le_pow_left₀ (Hpos x).le h 4
  have h2 := pow_le_pow_left₀ (show (0:ℤ)≤16 by decide) hb 3
  have h3 := mul_le_mul_of_nonneg_right h2 (Hpos x).le
  linarith only [h1,h3,hh,hb]

end SFC5
#print axioms SFC5.predecessor
#print axioms SFC5.decreases
