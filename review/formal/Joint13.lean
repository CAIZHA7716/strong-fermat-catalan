import Joint13Amounts

/-! Normalized joint local gains for the 13 profile.
The only chart inputs are the period presentation, the height of
the coordinate and one lower derivative bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace FC.Thirteen.Reading
open Jet Fibre
variable {K E : Type} [Field K] [Field E] {ν : Val K} {J : Lift ν E} {y : K}
    {w S g d : ℝ}

theorem dyadic (h : Reading J y 2 w S g) {c : ℚ} (hw : w=(c:ℝ)/4)
    (hy : Ge ν y c) (hd : Diff J y (-d)) (hc : 0≤(c:ℝ)) (hc' : (c:ℝ)≤1)
    (hh : 1/2≤d) (hcd : 3/2≤(c:ℝ)+d) :
    (amountTwo c d-S*w)/(Gain.mass u:ℝ)≤g := by
  obtain ⟨A,ra,da,p,r,t,hq,hv,hY,hD,ht,ha⟩ := h
  have hy' : Ge J.w r.Y c := hY.symm ▸ hy.map J
  have hd' : Ge J.w r.D (-d) := hD.symm ▸ (show Ge J.w (J.φ y*J.L y) (-d) from hd)
  have hb := amount_two hq hv ht hy' hd' hc hc' hh hcd
  rw [← hw] at hb
  exact (div_le_div_of_nonneg_right (sub_le_sub hb (le_refl (S*w))) supported.mass_pos.le).trans ha

theorem triadic (h : Reading J y 3 0 S g) (hy : Ge ν y (1/2)) (hd : Diff J y (-d))
    (hh : 1/2≤d) : amountThree d/(Gain.mass u:ℝ)≤g := by
  obtain ⟨A,ra,da,p,r,t,hq,hv,hY,hD,ht,ha⟩ := h
  have hy' : Ge J.w r.Y (1/2) := hY.symm ▸ hy.map J
  have hd' : Ge J.w r.D (-d) := hD.symm ▸ (show Ge J.w (J.φ y*J.L y) (-d) from hd)
  have hb := amount_three hq hv ht hy' hd' hh
  rw [mul_zero,sub_zero] at ha
  exact (div_le_div_of_nonneg_right hb supported.mass_pos.le).trans ha

theorem two0 (h : Reading J y 2 (3/16) (Test.cost .short) g)
    (hy : Ge ν y (3/4)) (hd : Diff J y (-1)) : 0.0081094≤g := by
  have hb := h.dyadic (c:=3/4) (by norm_num) (by simpa using hy) hd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hb
  exact numeric_two0.le.trans hb

theorem two3 (h : Reading J y 2 (1/4) (Test.cost .short) g)
    (hy : Ge ν y 1) (hd : Diff J y (-(1/2))) : 0.1885203≤g := by
  have hb := h.dyadic (c:=1) (by norm_num) (by simpa using hy) hd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hb
  exact numeric_two3.le.trans hb

theorem three (h : Reading J y 3 0 S g) (hy : Ge ν y (1/2)) (hd : Diff J y (-d))
    (hh : 1/2≤d) : -(0.24470+α*(d-1))≤g :=
  (numeric_three d).le.trans (h.triadic hy hd hh)

end FC.Thirteen.Reading
#print axioms FC.Thirteen.Reading.two0
#print axioms FC.Thirteen.Reading.two3
#print axioms FC.Thirteen.Reading.three
