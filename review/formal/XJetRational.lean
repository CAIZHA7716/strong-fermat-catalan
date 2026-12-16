import XJetMagnitude

/-! For integer parameters the nonrationality test for X can be done
without a field-automorphism construction. The trace gives H²=3w² with
w rational. The two fourth powers force a nonzero rational multiple
of H to be a nonzero rational, which is impossible. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace FC.Fibre.X
open Mark

variable {K : Type} [Field K] {n A B C : ℕ} {T i U : ℂ} {x s b c w : ℚ}

def H (i T : ℂ) := i*(T-T⁻¹)

theorem H_sq (hi : i^2= -1) (hu : U≠0) (hx : (x:ℂ)=U+U⁻¹) (hs : 4-x^2=3*s^2) :
    (H i (U^3))^2=((3*(s*(x^2-1))^2:ℚ):ℂ) := by
  have he : 3*(s*(x^2-1))^2=4-(x^3-3*x)^2 := by linear_combination -(x^2-1)^2*hs
  rw [he,Rat.cast_sub,Rat.cast_pow,trace3 hu hx,H,mul_pow,hi]
  push_cast
  field_simp
  ring

theorem H_four (hi : i^2= -1) (ht : T≠0) :
    (T-i)^4= -T^2*(H i T+2)^2 := by
  have he : T*(H i T+2) = i*(T^2-1)+2*T := by unfold H;field_simp
  rw [neg_mul,←mul_pow,he]
  linear_combination (T^4+4*T^2-4*i*T+i^2)*hi

theorem no_rat {u v : ℚ} (hu : u≠0) (he : u^2=3*v^2) : False := by
  have hx : v≠0 := by intro e;rw [e] at he;norm_num at he;exact hu he
  have hs : ¬ IsSquare (3:ℚ) := by decide +kernel
  apply hs
  rw [show (3:ℚ)=(u/v)^2 by rw [div_pow,he,mul_div_cancel_right₀ _ (pow_ne_zero 2 hx)]]
  exact IsSquare.sq _

theorem impossible (hc : c≠b) (hi : i^2= -1) (ht : T≠0)
    (he : (c:ℂ)*(T-i)^4=(b:ℂ)*(T+i)^4) (hh : (H i T)^2=((3*w^2:ℚ):ℂ)) : False := by
  have ep : (T+i)^4= -T^2*(-H i T+2)^2 := by
    simpa only [sub_neg_eq_add,H,neg_mul] using H_four (i:= -i) (by rw [neg_sq,hi]) ht
  rw [H_four hi ht,ep] at he
  have he' : (c:ℂ)*(H i T+2)^2=(b:ℂ)*(-H i T+2)^2 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 ht))
    linear_combination he
  have er : (((b-c)*(3*w^2+4):ℚ):ℂ) = ((4*(b+c):ℚ):ℂ)*H i T := by
    push_cast at hh ⊢
    linear_combination -he' + ((c:ℂ)-b)*hh
  have eh : ((b-c)*(3*w^2+4))^2=3*(4*(b+c)*w)^2 := by
    apply Rat.cast_injective (α:=ℂ)
    rw [Rat.cast_pow,er,mul_pow,hh]
    push_cast
    ring
  exact no_rat (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hc)) (by positivity)) eh

theorem nonrat {ζ : ℂ} (hz : standard ζ) (hi : i^2= -1) (hc : c≠b)
    (he : (c:ℂ)*(U^3-i)^4=(b:ℂ)*(U^3+i)^4) : ¬RationalPoint ζ U := by
  intro hp
  obtain ⟨hu,_,x,s,hx,hs⟩ := trace_of_rational hz hp
  exact impossible hc hi (pow_ne_zero 3 hu) he (H_sq hi hu hx hs)


variable [CharZero K]

theorem Param.rational (p : Param K A B C) (h : Input n A B C) :
    ∃ b : ℚ, (C:ℚ)≠b ∧ (C:K)*p.t^4=(b:K) := by
  have hh : ∃ b : ℚ, (C:K)*p.t^4=(b:K) := by
    rcases p.ht with e|e
    · exact ⟨B,by push_cast;exact e⟩
    · exact ⟨-(B:ℚ),by push_cast;exact e⟩
  obtain ⟨b,hb⟩ := hh
  refine ⟨b,?_,hb⟩
  intro e
  subst b
  push_cast at hb
  have h₀ : (C:K)*(1-p.t^4)=0 := by linear_combination -hb
  have ha := p.ha
  have hne : (A:K)≠0 := by exact_mod_cast h.hp.1.ne'
  rcases ha with e|e
  · exact hne (e.symm.trans h₀)
  · exact (neg_ne_zero.mpr hne) (e.symm.trans h₀)

theorem Marked.nonrational (r : Marked K A B C) (φ : K →+* ℂ) (h : Input n A B C) :
    ¬RationalPoint (φ r.ζ) (φ r.U) := by
  have he : r.U^3*(1-r.p.t)=r.p.i*(1+r.p.t) := by
    rw [r.hu,Param.R,div_mul_cancel₀ _ (r.p.sides h).1]
  have ht : r.U^3-r.p.i=r.p.t*(r.U^3+r.p.i) := by linear_combination he
  obtain ⟨b,hb,hc⟩ := r.p.rational h
  have hh : (C:K)*(r.U^3-r.p.i)^4=(b:K)*(r.U^3+r.p.i)^4 := by
    rw [ht,mul_pow,←mul_assoc,hc]
  apply nonrat (i:=φ r.p.i) _ _ hb
  · simpa only [map_sub,map_add,map_mul,map_natCast,map_ratCast,map_pow,Rat.cast_natCast]
      using congrArg φ hh
  · apply Gauss.zeta
    simpa only [map_add,map_pow,map_one,map_zero] using congrArg φ r.hz
  · simpa only [map_pow,map_neg,map_one] using congrArg φ r.p.hi

end FC.Fibre.X
#print axioms FC.Fibre.X.Marked.nonrational
