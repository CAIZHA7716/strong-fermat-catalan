import ATGLocalLogarithm

/-! The product and subtraction laws for the first coefficient,
including the exact integral error from the chosen brackets. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Fibre.ATG.Local.Coordinates
open Jet
open scoped Classical
variable {A C E K : Type} [CommRing A] [CommRing C] [Field E] [Field K] [NumberField K]
    {q : ℕ} {v : Val E} {p : Period A q v} {ν : Val K}
    (m : Coordinates p ν) (T : Thick p C) {x y : K}

theorem coeff_sub (hx : Ge ν x 0) (hy : Ge ν y 0) :
    ∃ z : A, m.coeff T (x-y) (hx.sub hy)=
      (m.coeff T x hx-m.coeff T y hy)+p.θ z := by
  have h : p.θ (m.s x hx-m.s y hy-m.s (x-y) (hx.sub hy))=0 := by
    rw [map_sub,map_sub,m.image,m.image,m.image,map_sub,sub_self]
  obtain ⟨z,hz⟩ := (p.ker _).mp h
  refine ⟨z,m.compare T (s:=m.s x hx-m.s y hy) (hx.sub hy) ?_ ?_⟩
  · linear_combination hz
  rw [map_sub,m.expand T hx,m.expand T hy,map_sub,T.eps_sub]
  ring

theorem coeff_mul (hx : Ge ν x 0) (hy : Ge ν y 0) (hn : x≠0) (hm : y≠0) :
    ∃ z : A, m.coeff T (x*y) (integral_product hx hy)=
      (m.coeff T x hx*m.φ y+m.φ x*m.coeff T y hy)+m.φ (x*y)*p.θ z := by
  have hj := integral_product hx hy
  obtain ⟨z,hz⟩ := m.change_bracket hj (mul_ne_zero hn hm)
    (p.mul (m.pure x hx) (m.pure y hy)) (by rw [map_mul,m.image,m.image,map_mul])
  refine ⟨z,?_⟩
  rw [← m.image _ hj,← map_mul]
  apply m.compare T hj hz
  rw [map_mul,m.expand T hx,m.expand T hy,add_mul,mul_add,mul_add,T.eps_mul_eps,
    T.mul_eps,T.eps_mul,T.agree,T.agree,m.image,m.image,map_mul,T.eps_add]
  ring

def L (x : K) :=
  if hx : Ge ν x 0 then m.coeff T x hx/m.φ x
  else -(m.coeff T x⁻¹ (inv_integral hx)/m.φ x⁻¹)

theorem L_int (hx : Ge ν x 0) : m.L T x=m.coeff T x hx/m.φ x := dite_eq_left hx

theorem L_inv (hx : ¬Ge ν x 0) : m.L T x⁻¹= -m.L T x := by
  rw [m.L_int T (inv_integral hx),L,dite_eq_right hx,neg_neg]

theorem L_mul_int (hx : Ge ν x 0) (hy : Ge ν y 0) (hn : x≠0) (hm : y≠0) :
    Ge v (m.L T (x*y)-(m.L T x+m.L T y)) 0 := by
  obtain ⟨z,hz⟩ := m.coeff_mul T hx hy hn hm
  rw [m.L_int T (integral_product hx hy),m.L_int T hx,m.L_int T hy,hz,map_mul]
  have hn' : m.φ x≠0 := by simpa using hn
  have hm' : m.φ y≠0 := by simpa using hm
  convert p.integral z using 1
  field_simp
  ring

theorem L_mul (hn : x≠0) (hm : y≠0) :
    Ge v (m.L T (x*y)-(m.L T x+m.L T y)) 0 :=
  LogExtension.all (m.L T) (m.L_inv T) (m.L_mul_int T) hn hm

variable [IsDomain A]

theorem L_times (hx : Ge ν x 0) : m.φ x*m.L T x=m.coeff T x hx := by
  by_cases h : x=0
  · subst x
    rw [map_zero,zero_mul,m.coeff_zero T hx]
  rw [m.L_int T hx,mul_div_cancel₀ _ (show m.φ x≠0 by simpa using h)]

theorem diff_sub (hx : Ge ν x 0) (hy : Ge ν y 0) :
    Ge v (m.φ (x-y)*m.L T (x-y)-(m.φ x*m.L T x-m.φ y*m.L T y)) 0 := by
  obtain ⟨z,hz⟩ := m.coeff_sub T hx hy
  rw [m.L_times T (hx.sub hy),m.L_times T hx,m.L_times T hy,hz,add_sub_cancel_left]
  exact p.integral z

def jet : Jet.Lift ν E where
  w := v
  φ := m.φ
  compatible := m.compat
  L := m.L T
  logMul _ _ hx hy := m.L_mul T hx hy
  diffSub _ _ hx hy := m.diff_sub T hx hy

theorem expansion (hx : Ge ν x 0) :
    T.algebraic m.φ x=T.ι (m.s x hx)+T.eps ((m.jet T).φ x*(m.jet T).L x) := by
  change T.algebraic m.φ x=T.ι (m.s x hx)+T.eps (m.φ x*m.L T x)
  rw [m.L_times T hx,m.expand T hx]

end FC.Fibre.ATG.Local.Coordinates
#print axioms FC.Fibre.ATG.Local.Coordinates.coeff_mul
#print axioms FC.Fibre.ATG.Local.Coordinates.jet
#print axioms FC.Fibre.ATG.Local.Coordinates.expansion
