import ATGLocalCoordinates

/-! An integral logarithmic derivative extends to the whole
multiplicative group by inversion. We use the identity modulo
integral error only after the division by the product. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet
variable {E K : Type} [Field E] [Field K] {v : Val E} {ν : Val K}
    {x y : K}

theorem integral_product (hx : Ge ν x 0) (hy : Ge ν y 0) : Ge ν (x*y) 0 := by
  simpa only [add_zero] using hx.mul hy

theorem inv_integral (hx : ¬Ge ν x 0) : Ge ν x⁻¹ 0 := by
  have hn : x≠0 := by
    rintro rfl
    exact hx (by unfold Ge;rw [ν.map_zero];exact le_top)
  obtain ⟨r,hr⟩ := Jet.finite ν hn
  have he : r<0 := lt_of_not_ge (fun h => hx (hr.ge.down h))
  exact hr.inv.ge.down (by linarith)

namespace LogExtension
variable (L : K → E) (rev : ∀ {x}, ¬Ge ν x 0 → L x⁻¹= -L x)
    (mul : ∀ {x y}, Ge ν x 0 → Ge ν y 0 → x≠0 → y≠0 →
      Ge v (L (x*y)-(L x+L y)) 0)

include rev mul in
theorem mixed (hx : Ge ν x 0) (hy : ¬Ge ν y 0) (hn : x≠0) (hm : y≠0) :
    Ge v (L (x*y)-(L x+L y)) 0 := by
  have hxy := mul_ne_zero hn hm
  by_cases h : Ge ν (x*y) 0
  · have he := mul h (inv_integral hy) hxy (inv_ne_zero hm)
    rw [mul_inv_cancel_right₀ hm,rev hy,
      show L x-(L (x*y)+ -L y)= -(L (x*y)-(L x+L y)) by ring,Ge,v.map_neg] at he
    exact he
  have he := mul hx (inv_integral h) hn (inv_ne_zero hxy)
  rw [show x*(x*y)⁻¹=y⁻¹ by field_simp,rev hy,rev h] at he
  convert he using 1
  ring

include rev mul in
theorem all (hn : x≠0) (hm : y≠0) : Ge v (L (x*y)-(L x+L y)) 0 := by
  by_cases hx : Ge ν x 0
  · by_cases hy : Ge ν y 0
    · exact mul hx hy hn hm
    exact mixed L rev mul hx hy hn hm
  by_cases hy : Ge ν y 0
  · rw [mul_comm,add_comm]
    exact mixed L rev mul hy hx hm hn
  have h : ¬Ge ν (x*y) 0 := by
    intro hxy
    have hi := integral_product hxy (inv_integral hy)
    rw [mul_inv_cancel_right₀ hm] at hi
    exact hx hi
  have he := mul (inv_integral hx) (inv_integral hy) (inv_ne_zero hn) (inv_ne_zero hm)
  rw [← mul_inv,rev h,rev hx,rev hy,
    show -L (x*y)-(-L x+ -L y)= -(L (x*y)-(L x+L y)) by ring,Ge,v.map_neg] at he
  exact he

end LogExtension
end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.LogExtension.all
