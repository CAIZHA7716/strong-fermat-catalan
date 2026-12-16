import ThirteenMarks

/-! The Möbius change of parameter for the second 24-point cover.
All the identities before the rationality test work over any field
of characteristic zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Thirteen.Dual
variable {K : Type} [Field K] {B C U X T : K}

def num (x : K) := 4*x*(x-2)^3*(2*x-1)^3
def den (x : K) := (1-x)^2*(1+x)^6

def fiber (B C U : K) : Prop := C*num (U^3)=B*den (U^3)

def relation (B C T : K) : Prop :=
  C*(T^2-1)*(9-T^2)^3=64*B*T^6

def parameter (U : K) := (1+U^3)/(1-U^3)

theorem coefficients (x : K) :
    num x=32*x-240*x^2+696*x^3-980*x^4+696*x^5-240*x^6+32*x^7 ∧
    den x=1+4*x+4*x^2-4*x^3-10*x^4-4*x^5+4*x^6+4*x^7+x^8 := by
  unfold num den
  constructor <;> ring

theorem reciprocal {x : K} (hx : x≠0) :
    num x⁻¹*x^8=num x ∧ den x⁻¹*x^8=den x := by
  unfold num den
  constructor <;> field_simp <;> ring

theorem fiber.nonzero (h : fiber B C U) (hb : B≠0) : U≠0 := by
  rintro rfl
  simp [fiber,num,den] at h
  exact hb h.symm

theorem fiber.inverse (h : fiber B C U) (hb : B≠0) : fiber B C U⁻¹ := by
  have hx := pow_ne_zero 3 (h.nonzero hb)
  obtain ⟨hn,hd⟩ := reciprocal hx
  unfold fiber
  rw [inv_pow]
  apply mul_right_cancel₀ (pow_ne_zero 8 hx)
  rw [mul_assoc,mul_assoc,hn,hd]
  exact h

theorem clear_num (hx : T*(1-X)=1+X) :
    (T^2-1)*(9-T^2)^3*(1-X)^8=64*num X := by
  have h : T^2*(1-X)^2=(1+X)^2 := by rw [←mul_pow,hx]
  have h₁ : (T^2-1)*(1-X)^2=4*X := by linear_combination h
  have h₂ : (9-T^2)*(1-X)^2=4*(X-2)*(2*X-1) := by linear_combination -h
  calc
    _ = ((T^2-1)*(1-X)^2)*((9-T^2)*(1-X)^2)^3 := by ring
    _ = _ := by rw [h₁,h₂,num];ring

theorem clear_den (hx : T*(1-X)=1+X) :
    T^6*(1-X)^8=den X := by
  calc
    _ = (1-X)^2*(T*(1-X))^6 := by ring
    _ = _ := by rw [hx,den]

theorem relation.square (h : relation B C T) :
    C*((T^2)^2+18*T^2-27)^2=64*(C-B)*(T^2)^3 := by
  unfold relation at h
  linear_combination -h

variable [CharZero K]

theorem fiber.exclude (h : fiber B C U) (hc : C≠0) :
    1-U^3≠0 ∧ 1+U^3≠0 := by
  unfold fiber at h
  constructor
  · intro e
    have h₁ := (sub_eq_zero.mp e).symm
    rw [h₁] at h
    norm_num [num,den] at h
    exact hc h
  · intro e
    have h₁ : U^3= -1 := by linear_combination e
    rw [h₁] at h
    norm_num [num,den] at h
    exact hc h

theorem relation_iff (hn : 1-X≠0) (hx : T*(1-X)=1+X) :
    relation B C T ↔ C*num X=B*den X := by
  have h : (C*(T^2-1)*(9-T^2)^3-64*B*T^6)*(1-X)^8=64*(C*num X-B*den X) := by
    linear_combination C*clear_num hx - 64*B*clear_den hx
  have e := congrArg (fun a : K => a=0) h
  simpa only [relation,mul_eq_zero,sub_eq_zero,pow_ne_zero 8 hn,or_false,false_or,
    show (64:K)≠0 by norm_num,eq_iff_iff] using e

theorem fiber.parameter_eq (h : fiber B C U) (hc : C≠0) :
    parameter U*(1-U^3)=1+U^3 := div_mul_cancel₀ _ (h.exclude hc).1

theorem fiber.parameter_ne (h : fiber B C U) (hc : C≠0) :
    parameter U≠0 := div_ne_zero (h.exclude hc).2 (h.exclude hc).1

theorem fiber.to_relation (h : fiber B C U) (hc : C≠0) :
    relation B C (parameter U) :=
  (relation_iff (h.exclude hc).1 (h.parameter_eq hc)).mpr h

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.relation_iff
#print axioms FC.Thirteen.Dual.fiber.to_relation
#print axioms FC.Thirteen.Dual.relation.square
