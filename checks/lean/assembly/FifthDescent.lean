import FifthTwist

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace SFC5.Twist
open FC.Mordell FC.CycloFive
variable {x y z : ℚ} {a d : ℤ}

theorem roots (hd : Kind d) (ha : a=5*d ∨ a= -10*d)
    (hx : free x) (hc : curve a (5*d^2) x) :
    ∃ u v : ℚ, x=u^2 ∧ v^2=x^2+a*x+((5*d^2:ℤ):ℚ) := by
  obtain ⟨_,u,hu⟩ := positive_square hd ha hx hc
  obtain ⟨w,hw⟩ := hc
  exact ⟨u,w/u,hu,by rw [div_pow,←hu,hw,mul_div_cancel_left₀ _ hx.nz]⟩

theorem forward (h : Kind d) (hx : free x) (hc : curve (-10*d) (5*d^2) x) :
    ∃ y : ℚ, free y ∧ curve (5*d) (5*d^2) y ∧
       y^2+((5*d:ℤ):ℚ)*y+((5*d^2:ℤ):ℚ)=(1:ℤ)*x*y := by
  obtain ⟨u,v,hu,hv⟩ := roots h (Or.inr rfl) hx hc
  let t := (x-5*d+v)/2
  have he : t^2+((5*d:ℤ):ℚ)*t+((5*d^2:ℤ):ℚ)=(1:ℤ)*x*t := by
    unfold t
    push_cast at hv ⊢
    linear_combination hv/4
  have hn : t ≠ 0 := by
    intro h0
    rw [h0] at he
    rcases h with rfl|rfl <;> norm_num at he
  apply norm_lift (forward_kind h) hn he
  refine ⟨u*t,?_⟩
  rw [he,hu];push_cast;ring

theorem backward (h : Kind d) (hx : free x) (hc : curve (5*d) (5*d^2) x) :
    ∃ y : ℚ, free y ∧ curve (-10*d) (5*d^2) y ∧
       y^2+((-10*d:ℤ):ℚ)*y+((5*d^2:ℤ):ℚ)=(4:ℤ)*x*y := by
  obtain ⟨u,v,hu,hv⟩ := roots h (Or.inl rfl) hx hc
  let t := 2*x+5*d+2*v
  have he : t^2+((-10*d:ℤ):ℚ)*t+((5*d^2:ℤ):ℚ)=(4:ℤ)*x*t := by
    unfold t
    push_cast at hv ⊢
    linear_combination 4*hv
  have hn : t ≠ 0 := by
    intro h0
    rw [h0] at he
    rcases h with rfl|rfl <;> norm_num at he
  apply norm_lift (main_kind h) hn he
  refine ⟨2*u*t,?_⟩
  rw [he,hu];push_cast;ring

theorem strict (h : Kind d)
    (hy : free y) (hcy : curve (5*d) (5*d^2) y)
    (hz : free z) (hcz : curve (-10*d) (5*d^2) z)
    (h₁ : y^2+((5*d:ℤ):ℚ)*y+((5*d^2:ℤ):ℚ)=(1:ℤ)*x*y)
    (h₂ : z^2+((-10*d:ℤ):ℚ)*z+((5*d^2:ℤ):ℚ)=(4:ℤ)*y*z) :
    z.den < x.den := by
  obtain ⟨hxy,h₃⟩ := lower (forward_kind h) hy h₁
  obtain ⟨hyz,h₄⟩ := lower (main_kind h) hz h₂
  by_contra! ht
  have hp := Rat.num_pos.mpr (positive_square h (Or.inl rfl) hy hcy).1
  have hq := Rat.num_pos.mpr (positive_square h (Or.inr rfl) hz hcz).1
  have h₅ := h₃ (by omega)
  have h₆ := h₄ (by omega)
  have hh := integral_relation h₂
  have he : y.den=z.den := by omega
  rw [he,show y.num=1 by omega,show z.num=1 by omega] at hh
  have hQ : quad (-10*d) (5*d^2) 1 z.den=4 := by
    apply mul_left_cancel₀ (show (z.den:ℤ)≠0 by positivity)
    rw [hh];ring
  unfold quad at hQ
  have hf : (5:ℤ) ∣ 3 := ⟨-2*d*z.den+d^2*(z.den:ℤ)^2,by linarith only [hQ]⟩
  omega

theorem descend (h : Kind d) (hx : free x) (hc : curve (-10*d) (5*d^2) x) :
    False := by
  generalize he : x.den=n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    obtain ⟨y,hy,hcy,h₁⟩ := forward h hx hc
    obtain ⟨z,hz,hcz,h₂⟩ := backward h hy hcy
    have ht := strict h hy hcy hz hcz h₁ h₂
    exact ih z.den (by omega) hz hcz rfl

theorem no_curve (h : Kind d) (hx : x ≠ 0) (hc : curve (-10*d) (5*d^2) x) :
    False := by
  let y := (x^2+((-10*d:ℤ):ℚ)*x+((5*d^2:ℤ):ℚ))/x
  have he : x^2+((-10*d:ℤ):ℚ)*x+((5*d^2:ℤ):ℚ)=(1:ℤ)*y*x := by
    unfold y;rw [Int.cast_one,one_mul,div_mul_cancel₀ _ hx]
  obtain ⟨z,hz,hcz,_⟩ := norm_lift (main_kind h) hx he hc
  exact descend h hz hcz

theorem no_quartic {S D w : ℤ} (h : Kind d) (hs : S ≠ 0) (hd : D ≠ 0)
    (he : S^4 - 10*S^2*D^2 + 5*D^4 = d*w^2) : False := by
  let t := (S:ℚ)/D
  have hn : (D:ℚ) ≠ 0 := by exact_mod_cast hd
  have ht : t ≠ 0 := div_ne_zero (by exact_mod_cast hs) hn
  have hd' : 0 < (d:ℚ) := by rcases h with rfl|rfl <;> norm_num
  apply no_curve h (x:=(d:ℚ)*t^2) (by positivity)
  refine ⟨(d:ℚ)^2*t*w/D^2,?_⟩
  have hq : (S:ℚ)^4-10*S^2*D^2+5*D^4=d*w^2 := by exact_mod_cast he
  unfold t;push_cast
  field_simp
  linear_combination -hq

end SFC5.Twist
#print axioms SFC5.Twist.no_curve
#print axioms SFC5.Twist.no_quartic
