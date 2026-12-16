import Dual24Map

/-! A rational Eisenstein mark on the second cover forces C to be
minus three times a rational square. At exponent thirteen this gives
the explicit exceptional shape on the integer base. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Thirteen.Dual
open Mark

private theorem trace_parameter {T X t : ℂ} (hx : X≠0) (ht : t=X+X⁻¹)
    (he : T*(1-X)=1+X) : (t-2)*T^2=t+2 := by
  have h : X*t=X^2+1 := by rw [ht,mul_add,mul_inv_cancel₀ hx];ring
  apply mul_left_cancel₀ hx
  linear_combination (T^2-1)*h+(T*(1-X)+1+X)*he

private theorem trace_imaginary {x s : ℚ} {T : ℂ}
    (hs : 4-x^2=3*s^2)
    (ht : (((x^3-3*x:ℚ):ℂ)-2)*T^2=((x^3-3*x:ℚ):ℂ)+2) :
    ∃ q : ℚ, T^2=((-3*q^2:ℚ):ℂ) := by
  let t : ℚ := x^3-3*x
  change ((t:ℂ)-2)*T^2=(t:ℂ)+2 at ht
  have hn : (t:ℂ)-2≠0 := by
    intro h
    rw [sub_eq_zero.mp h] at ht
    norm_num at ht
  have hn' : t-2≠0 := by exact_mod_cast hn
  let q : ℚ := s*(x^2-1)/(t-2)
  have hq : (t-2)*q=s*(x^2-1) := mul_div_cancel₀ _ hn'
  have he : (t-2)*(-3*q^2)=t+2 := by
    apply mul_left_cancel₀ hn'
    calc
      _ = -3*((t-2)*q)^2 := by ring
      _ = _ := by
        rw [hq]
        unfold t
        linear_combination (x^2-1)^2*hs
  refine ⟨q,?_⟩
  apply mul_left_cancel₀ hn
  rw [ht]
  exact_mod_cast he.symm

theorem rational_parameter {ζ U T : ℂ} (hζ : standard ζ)
    (he : T*(1-U^3)=1+U^3) (hp : RationalPoint ζ U) :
    ∃ q : ℚ, T^2=((-3*q^2:ℚ):ℂ) := by
  obtain ⟨hu,_,x,s,hx,hs⟩ := trace_of_rational hζ hp
  exact trace_imaginary hs (trace_parameter (pow_ne_zero 3 hu) (trace3 hu hx) he)

private theorem extract {a C q z : ℚ} (ha : a≠0) (hz : z≠0) (he : z= -3*q^2)
    (h : C*(z^2+18*z-27)^2=64*a^2*z^3) : ∃ r : ℚ, C= -3*r^2 := by
  have hd : z^2+18*z-27≠0 := by
    intro h₀
    rw [h₀,zero_pow (by decide : 2≠0),mul_zero] at h
    exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha))
      (pow_ne_zero 3 hz)) h.symm
  refine ⟨8*a*q*z/(z^2+18*z-27),?_⟩
  rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero 2 hd)]
  linear_combination h+64*a^2*z^2*he

theorem obstruction {a : ℕ} {B C : ℤ} {ζ U : ℂ} (ha : 0<a) (_hb : B≠0)
    (hc : C≠0) (eq : (a:ℤ)^2+B=C) (hζ : standard ζ)
    (hf : fiber (B:ℂ) (C:ℂ) U) (hp : RationalPoint ζ U) :
    ∃ r : ℚ, (C:ℚ)= -3*r^2 := by
  have hc' : (C:ℂ)≠0 := by exact_mod_cast hc
  obtain ⟨q,hq⟩ := rational_parameter hζ (hf.parameter_eq hc') hp
  let z : ℚ := -3*q^2
  have hz : z≠0 := by
    intro h
    have hu := pow_ne_zero 2 (hf.parameter_ne hc')
    exact hu (hq.trans (by change (z:ℂ)=0;rw [h,Rat.cast_zero]))
  apply extract (q:=q) (z:=z) (by positivity : (a:ℚ)≠0) hz rfl
  have he : (C:ℂ)-B=(a:ℂ)^2 := by
    have e : (a:ℂ)^2+B=C := by exact_mod_cast eq
    linear_combination -e
  have h := (hf.to_relation hc').square
  change parameter U^2=(z:ℂ) at hq
  rw [hq,he] at h
  exact_mod_cast h

theorem shape {c : ℕ} {C : ℤ} (hc : C≠0) (hc' : C.natAbs=c^13)
    (h : ∃ r : ℚ, (C:ℚ)= -3*r^2) : C<0 ∧ Shape c := by
  obtain ⟨r,hr⟩ := h
  have hneg : C<0 := by
    have hn : (C:ℚ)≤0 := by nlinarith [sq_nonneg r]
    exact lt_of_le_of_ne (by exact_mod_cast hn) hc
  have he : (c:ℤ)^13= -C := by
    rw [←Nat.cast_pow,←hc',Int.natCast_natAbs,abs_of_neg hneg]
  have hq : (c:ℚ)^13=3*r^2 := by
    have hq' : (c:ℚ)^13= -(C:ℚ) := by exact_mod_cast he
    rw [hq',hr];ring
  have cp : c≠0 := by
    intro h
    rw [h] at he
    norm_num at he
    exact hc he
  have cn : (c:ℚ)≠0 := by exact_mod_cast cp
  refine ⟨hneg,shape_of_square (Rat.isSquare_natCast_iff.mp ?_)⟩
  refine ⟨3*r/(c:ℚ)^6,?_⟩
  rw [←pow_two,div_pow,eq_div_iff (pow_ne_zero _ (pow_ne_zero _ cn))]
  push_cast
  linear_combination 3*hq

theorem exceptional {a c : ℕ} {B C : ℤ} {ζ U : ℂ} (ha : 0<a) (hb : B≠0)
    (hc : C≠0) (eq : (a:ℤ)^2+B=C) (hζ : standard ζ)
    (hf : fiber (B:ℂ) (C:ℂ) U) (hp : RationalPoint ζ U) (hc' : C.natAbs=c^13) :
    C<0 ∧ Shape c :=
  shape hc hc' (obstruction ha hb hc eq hζ hf hp)

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.rational_parameter
#print axioms FC.Thirteen.Dual.obstruction
#print axioms FC.Thirteen.Dual.exceptional
