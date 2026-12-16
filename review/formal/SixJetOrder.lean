import SixJetBase

/-! Finite heights of the homogeneous row and separation of the
two conjugate cubic numerators. This includes the place above two. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.Six
open Jet
variable {K E : Type} [Field K] [Field E] {v : Val K}
    {a b B C q n : ℕ} {x y : K} {d t : ℝ}

theorem m_dvd (hb : m q B≠0) : q∣B := by
  by_contra h
  exact m_ne hb (Nat.factorization_eq_zero_of_not_dvd h)

theorem Input.other (h : Input a B C) (hq : q.Prime) (hc : m q C≠0) : m q B=0 := by
  by_contra hb
  have hd := Nat.dvd_gcd (m_dvd hb) (m_dvd hc)
  rw [h.hp.2.2.2.2.2.1] at hd
  exact hq.not_dvd_one hd

theorem e2bounds (q : ℕ) : 0≤e₂ q ∧ e₂ q≤1 := by unfold e₂;split <;> norm_num
theorem e3bounds (q : ℕ) : 0≤e₃ q ∧ e₃ q≤1 := by unfold e₃;split <;> norm_num

namespace Root
variable (r : Root K a C)

def row (v : Val K) := (min (v r.rowX) (v r.rowY)).untop₀

theorem units (h : Input a B C) (hv : Normal v q) (hb : m q B=0) :
    Eqv v r.X 0 ∧ Eqv v r.Y 0 := by
  obtain ⟨u,w,hu,hw,h1,h2,h3⟩ := r.factors h hv
  rw [hb] at h3
  rw [show u=0 by linarith] at hu
  rw [show w=0 by linarith] at hw
  exact ⟨hu,hw⟩

theorem separated (h : Input a B C) (hv : Normal v q) (hc : m q C=0)
    (hb : 3≤m q B) :
    (Eqv v r.X (m q B-e₂ q) ∧ Eqv v r.Y (e₂ q)) ∨
    (Eqv v r.Y (m q B-e₂ q) ∧ Eqv v r.X (e₂ q)) := by
  have he := (e2bounds q).2
  have hd : Eqv v (r.X-r.Y) (e₂ q) := by
    have hy := r.yval h hv
    rw [hc,zero_div] at hy
    rw [show r.X-r.Y=2*r.y by unfold X Y;ring]
    simpa only [add_zero] using (v2 hv).mul hy
  obtain ⟨u,w,hu,hw,h1,h2,h3⟩ := r.factors h hv
  rcases le_total w u with hs|hs
  · have ha := hd.sub_ge hu.ge (by linarith)
    rw [show r.X-r.Y-r.X= -r.Y by ring] at ha
    have hh := hw.neg.unique ha
    left
    exact ⟨by rwa [show m q B-e₂ q=u by linarith], by rwa [←hh]⟩
  · have ha := hd.add_ge hw.ge (by linarith)
    rw [sub_add_cancel] at ha
    have hh := hu.unique ha
    right
    exact ⟨by rwa [show m q B-e₂ q=w by linarith], by rwa [←hh]⟩

theorem min_row (hv : Normal v q) (hr : Eqv v r.R t) :
    min (v r.rowX) (v r.rowY)=↑(t+bottom v r.z (r.z^2) r.U) := by
  have hX : r.rowX=r.R*(1-r.U) := by
    unfold rowX U;field_simp [hr.ne]
  have hY : r.rowY=r.R*(r.z-r.z^2*r.U) := by
    unfold rowY U;field_simp [hr.ne]
  rw [hX,hY,v.map_mul,v.map_mul,min_add_add_left,show v r.R=↑t from hr,
    bottom_eq (normal_at hv) (eisen r.hz),WithTop.coe_add]

theorem actual (h : Input a B C) (hv : Normal v q) :
    min (v r.rowX) (v r.rowY)=↑(r.row v) := by
  obtain ⟨_,_,hx,hy,_⟩ := r.factors h hv
  unfold row
  rw [r.min_row hv (r.sides hx hy).2,WithTop.untop₀_coe]

theorem row_eq (hv : Normal v q) (hx : Eqv v r.X d) (hy : Eqv v r.Y t) :
    r.row v = min d t/3 + extra v r.z (r.z^2) r.U := by
  unfold row extra
  rw [r.min_row hv (r.sides hx hy).2,WithTop.untop₀_coe,(r.Uval hx hy).ord]
  by_cases h : d≤t
  · rw [min_eq_left h,min_eq_right (by linarith : (d-t)/3≤0)];ring
  · rw [min_eq_right (le_of_not_ge h),min_eq_left (by linarith : 0≤(d-t)/3)];ring

theorem row_nonneg (h : Input a B C) (hv : Normal v q) : 0≤r.row v := by
  obtain ⟨_,_,hx,hy,hd,ht,_⟩ := r.factors h hv
  rw [r.row_eq hv hx hy]
  exact add_nonneg (div_nonneg (le_min hd ht) (by norm_num))
    (extra_nonneg (normal_at hv) (eisen r.hz) _)

theorem row_two (h : Input a B C) (hv : Normal v 2) (hc : m 2 C=0)
    (hb : 3≤m 2 B) : 1/3≤r.row v := by
  have hh := extra_nonneg (normal_at hv) (eisen r.hz) r.U
  rcases r.separated h hv hc hb with ⟨hx,hy⟩|⟨hy,hx⟩
  · rw [r.row_eq hv hx hy,min_eq_right (by unfold e₂;norm_num;linarith)]
    change 1/3≤1/3+_
    linarith only [hh]
  · rw [r.row_eq hv hx hy,min_eq_left (by unfold e₂;norm_num;linarith)]
    change 1/3≤1/3+_
    linarith only [hh]

theorem row_three (h : Input a B C) (hv : Normal v 3) (hb : m 3 B=0)
    (hm : 2≤d) (hu : Eqv v (r.U^3-1) d) : 1/2≤r.row v := by
  obtain ⟨hx,hy⟩ := r.units h hv hb
  rw [r.row_eq hv hx hy,min_self,zero_div,zero_add]
  exact short_extra (normal_at hv) r.hz hm hu

end Root
end FC.Fibre.Six
#print axioms FC.Fibre.Six.Root.row_eq
#print axioms FC.Fibre.Six.Root.row_two
#print axioms FC.Fibre.Six.Root.row_three
