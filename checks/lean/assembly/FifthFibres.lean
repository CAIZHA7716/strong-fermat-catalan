import FifthJointBox

/- Exceptional fibres of the smaller projection. Neither step assumes
   gcd(x,y)=1. The auxiliary quartic has no projective zero mod 13. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace SFC5

theorem mod13 : ∀ b g : ZMod 13,
    4*b^4+5*b^3*g-80*b*g^3-160*g^4=0 → b=0 ∧ g=0 := by
  decide +kernel

theorem quartic13 (b g : ℤ) (hg : g ≠ 0)
    (h : 4*b^4+5*b^3*g-80*b*g^3-160*g^4=0) : False := by
  have h' := congrArg (fun x : ℤ => (x:ZMod 13)) h
  push_cast at h'
  have hm := mod13 b g h'
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd] at hm
  norm_num at hm
  obtain ⟨⟨B,rfl⟩,⟨G,rfl⟩⟩ := hm
  exact quartic13 B G (by intro e;subst G;norm_num at hg) (by linarith only [h])
termination_by g.natAbs
decreasing_by
  have hg' : g=13*G := by assumption
  rw [hg',Int.natAbs_mul]
  norm_num
  have hn : G.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by intro e;subst G;norm_num at hg)
  omega

variable {a b d e g s t x y : ℤ} {v : Coeff}

theorem plain_d (ho : ¬(2:ℤ) ∣ s) (ht : t ≠ 0) (he : v.square = line s t)
    (hd : v.d=0) : False := by
  obtain ⟨a,b,d,e,g⟩ := v
  have ha := (AtTwo.plain_parity ho he).1
  change d=0 at hd
  subst d
  simp only [Coeff.square,line,Coeff.mk.injEq] at he
  obtain ⟨_,hB,hC,hD,hE⟩ := he
  have h : 10*b*e^2=0 := by linear_combination b*hB+4*e*hE-2*a*hC
  have hb : b=0 := by
    rcases mul_eq_zero.mp h with h|h
    · exact (mul_eq_zero.mp h).resolve_left (by decide)
    · have := sq_eq_zero_iff.mp h
      subst e
      nlinarith only [hC]
  subst b
  have he : e=0 := by nlinarith only [hB]
  subst e
  have h : a*g=0 := by linarith only [hE]
  have ha' : a ≠ 0 := by omega
  have hg := (mul_eq_zero.mp h).resolve_left ha'
  subst g
  exact ht (by linarith only [hD])

theorem plain_diag (ho : ¬(2:ℤ) ∣ s) (ht : t ≠ 0) (he : v.square = line s t)
    (hf : v.d+2*v.g=0) : False := by
  obtain ⟨a,b,d,e,g⟩ := v
  have ha := (AtTwo.plain_parity ho he).1
  change d+2*g=0 at hf
  have hg : g ≠ 0 := by
    intro h
    apply plain_d ho ht he
    change d=0
    omega
  have hd : d= -2*g := by omega
  subst d
  simp only [Coeff.square,line,Coeff.mk.injEq] at he
  obtain ⟨_,hB,hC,_,hE⟩ := he
  have hp : b^2+8*g^2+4*(b+g)*e=0 := by linear_combination hC+2*hE
  have hq : g*e^2-b^2*e-2*b*g^2-4*g^3=0 := by
    linarith only [congrArg (fun x : ℤ => g*x) hB,congrArg (fun x : ℤ => b*x) hE]
  have h : b*(4*b^4+5*b^3*g-80*b*g^3-160*g^4)=0 := by
    linear_combination (4*(b+g))^2*hq + (g*(b^2+8*g^2-4*(b+g)*e)+b^2*(4*(b+g)))*hp
  have hb := (mul_eq_zero.mp h).resolve_right (fun H => quartic13 b g hg H)
  subst b
  have h : (a+2*g)*g=0 := by linarith only [hE]
  have := (mul_eq_zero.mp h).resolve_right hg
  omega

theorem unit_diag (hc : IsCoprime s t) (he : v.square.timesU = line s t)
    (hu : 2*v.a+3*v.b+v.d=0) (hw : v.e+v.g=0) : s=1 ∧ t=1 := by
  obtain ⟨a,b,d,e,g⟩ := v
  change 2*a+3*b+d=0 at hu
  change e+g=0 at hw
  have hd : d= -2*a-3*b := by omega
  have hg : g= -e := by omega
  subst d g
  have h := he
  simp only [Coeff.square,Coeff.timesU,line,Coeff.mk.injEq] at h
  obtain ⟨_,hB,hC,_,hE⟩ := h
  have hf : (a+b-e)*(4*(a+b)-e)=0 := by linarith only [hE]
  have h0 : e=0 := by
    rcases mul_eq_zero.mp hf with h|h
    · rw [show e=a+b by omega] at hB hC ⊢
      have : (a+b)^2=0 := by linarith only [hB,hC]
      exact sq_eq_zero_iff.mp this
    · rw [show e=4*(a+b) by omega] at hB hC ⊢
      have : (4*(a+b))^2=0 := by linarith only [hB,hC]
      exact sq_eq_zero_iff.mp this
  apply odd_zero hc _ he h0
  simp [h0]

end SFC5
#print axioms SFC5.plain_d
#print axioms SFC5.plain_diag
#print axioms SFC5.unit_diag
