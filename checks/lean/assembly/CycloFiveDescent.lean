import CycloFiveSigns

/-! The twist 5 w² = Φ₅(m,n). Two consecutive lifts through
y² = x(x² + a x + 125), a=50 and -25, strictly reduce the denominator.
No rank table, computed group order, or native evaluation is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace FC.CycloFive
open Mordell
variable {x y z : ℚ} {a : ℤ}

theorem root (hx : free x) (ha : a=50 ∨ a= -25) (h : curve a 125 x) :
    ∃ r v : ℚ, x=r^2 ∧ v^2=x^2+a*x+125 := by
  obtain ⟨r,hr⟩ := hx.square ha h
  obtain ⟨w,hw⟩ := h
  refine ⟨r,w/r,hr,?_⟩
  push_cast at hw
  rw [div_pow,←hr,hw,mul_div_cancel_left₀ _ hx.nz]

theorem forward (hx : free x) (h : curve 50 125 x) :
    ∃ y : ℚ, free y ∧ curve (-25) 125 y ∧ y^2+((-25:ℤ):ℚ)*y+125=(1:ℤ)*x*y := by
  obtain ⟨r,v,hr,hv⟩ := root hx (Or.inl rfl) h
  let t := (x+25+v)/2
  have he : t^2+((-25:ℤ):ℚ)*t+125=(1:ℤ)*x*t := by
    unfold t
    norm_num at hv ⊢
    linear_combination hv/4
  have ht : t≠0 := by intro h0;norm_num [h0] at he
  have hf : curve (-25) 125 t := by
    refine ⟨r*t,?_⟩
    rw [show ((125:ℤ):ℚ)=125 by norm_num,he,hr];push_cast;ring
  exact normalize_back hf (by decide) ht he

theorem backward (hx : free x) (h : curve (-25) 125 x) :
    ∃ y : ℚ, free y ∧ curve 50 125 y ∧ y^2+((50:ℤ):ℚ)*y+125=(4:ℤ)*x*y := by
  obtain ⟨r,v,hr,hv⟩ := root hx (Or.inr rfl) h
  let t := 2*x-25+2*v
  have he : t^2+((50:ℤ):ℚ)*t+125=(4:ℤ)*x*t := by
    unfold t
    norm_num at hv ⊢
    linear_combination 4*hv
  have ht : t≠0 := by intro h0;norm_num [h0] at he
  have hf : curve 50 125 t := by
    refine ⟨2*r*t,?_⟩
    rw [show ((125:ℤ):ℚ)=125 by norm_num,he,hr];push_cast;ring
  exact normalize_back hf (by decide) ht he

theorem no_equal (hy : y.num.natAbs=1) (hz : z.num.natAbs=1)
    (he : z^2+((50:ℤ):ℚ)*z+125=(4:ℤ)*y*z) (hd : y.den=z.den) : False := by
  have h := integral_relation (x:=y) (y:=z) (a:=50) (b:=125) (k:=4)
    (by rw [show ((125:ℤ):ℚ)=125 by norm_num];exact he)
  have hp : 0<(z.den:ℤ) := by exact_mod_cast z.den_pos
  rw [hd] at h
  have hh : quad 50 125 z.num z.den=4*y.num*z.num := by
    apply mul_left_cancel₀ hp.ne'
    rw [h]
    ring
  unfold quad at hh
  have h₁ : y.num=1 ∨ y.num= -1 := by omega
  have h₂ : z.num=1 ∨ z.num= -1 := by omega
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rw [h₁,h₂] at hh <;>
    nlinarith only [hp,hh,mul_nonneg hp.le (show 0≤(z.den:ℤ)-1 by omega)]

theorem descend (hx : free x) (h : curve 50 125 x) : False := by
  generalize hd : x.den=n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    obtain ⟨y,hy,hf,he⟩ := forward hx h
    obtain ⟨z,hz,hg,hz'⟩ := backward hy hf
    obtain ⟨h₁,h₂⟩ := decrease hy he
    obtain ⟨h₃,h₄⟩ := decrease hz hz'
    rcases lt_or_ge z.den n with hl|hl
    · exact ih _ hl hz hg rfl
    exact no_equal (h₂ (by omega)) (h₄ (by omega)) hz' (by omega)

theorem none (hx : x≠0) (h : curve 50 125 x) : False := by
  obtain ⟨z,hz,he,_⟩ := normalize h (by decide) hx
  exact descend hz he

def phi (p q : ℤ) := p^4+p^3*q+p^2*q^2+p*q^3+q^4

theorem quartic {p q w : ℤ} (hs : p+q≠0) (hd : p≠q) (he : phi p q=5*w^2) : False := by
  have hs' : (p:ℚ)+q≠0 := by exact_mod_cast hs
  have hd' : (p:ℚ)-q≠0 := sub_ne_zero.mpr (by exact_mod_cast hd)
  let r := ((p:ℚ)-q)/(p+q)
  let t := 4*(w:ℚ)/(p+q)^2
  have hr : r≠0 := div_ne_zero hd' hs'
  have hh : t^2=1+2*r^2+r^4/5 := by
    have h0 : (p:ℚ)^4+p^3*q+p^2*q^2+p*q^3+q^4=5*(w:ℚ)^2 := by
      unfold phi at he;exact_mod_cast he
    unfold r t
    field_simp
    linarith only [h0]
  apply none (x:=5*r^2) (by positivity)
  refine ⟨25*r*t,?_⟩
  push_cast
  rw [mul_pow,hh]
  ring

end FC.CycloFive
#print axioms FC.CycloFive.none
#print axioms FC.CycloFive.quartic
