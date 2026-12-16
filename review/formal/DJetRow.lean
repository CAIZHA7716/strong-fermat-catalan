import DJetBase
import JetDepth

/-! Exact finite content and the valuations of the two cubic numerators.
The same separation argument handles both dyadic subcases at once. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.D.Root
open Jet Six
variable {K : Type} [Field K] {v : Val K} {A B C q : ℕ} {k t : ℝ}
  (r : D.Root K B C)

def row (v : Val K) := (min (v r.rowX) (v r.rowY)).untop₀

theorem content (hv : Normal v q) (hr : Eqv v r.R t) :
    min (v r.rowX) (v r.rowY)=↑(t+bottom v r.z (r.z^2) r.U) := by
  have hX : r.rowX=r.R*(1-r.U) := by unfold rowX U;field_simp [hr.ne]
  have hY : r.rowY=r.R*(r.z-r.z^2*r.U) := by unfold rowY U;field_simp [hr.ne]
  rw [hX,hY,v.map_mul,v.map_mul,min_add_add_left,show v r.R=↑t from hr,
    bottom_eq (normal_at hv) (eisen r.hz),WithTop.coe_add]

theorem actual (h : D.Input A B C) (hv : Normal v q) :
    min (v r.rowX) (v r.rowY)=↑(r.row v) := by
  obtain ⟨_,_,hx,hy,_⟩ := r.factors h hv
  unfold row
  rw [r.content hv (r.sides hx hy).2,WithTop.untop₀_coe]

theorem row_eq (hv : Normal v q) (hx : Eqv v r.X k) (hy : Eqv v r.Y t) :
    r.row v = min k t/3 + extra v r.z (r.z^2) r.U := by
  unfold row extra
  rw [r.content hv (r.sides hx hy).2,WithTop.untop₀_coe,(r.Uval hx hy).ord]
  by_cases h : k≤t
  · rw [min_eq_left h,min_eq_right (by linarith : (k-t)/3≤0)];ring
  · rw [min_eq_right (le_of_not_ge h),min_eq_left (by linarith : 0≤(k-t)/3)];ring

theorem row_ge (hv : Normal v q) (hx : Eqv v r.X k) (hy : Eqv v r.Y t) :
    min k t/3 ≤ r.row v := by
  rw [r.row_eq hv hx hy]
  exact le_add_of_nonneg_right (extra_nonneg (normal_at hv) (eisen r.hz) _)

theorem row_nonneg (h : D.Input A B C) (hv : Normal v q) : 0≤r.row v := by
  obtain ⟨_,_,hx,hy,hd,ht,_⟩ := r.factors h hv
  exact (div_nonneg (le_min hd ht) (by norm_num : (0:ℝ)≤3)).trans (r.row_ge hv hx hy)

theorem units (h : D.Input A B C) (hv : Normal v q) (ha : m q A=0) :
    Eqv v r.X 0 ∧ Eqv v r.Y 0 := by
  obtain ⟨u,w,hu,hw,h₁,h₂,h₃⟩ := r.factors h hv
  exact ⟨hu.shift (by linarith),hw.shift (by linarith)⟩

theorem mid (h : D.Input A B C) (hv : Normal v q) (hc : m q C=0) :
    Eqv v (r.X+r.Y) (e₂ q) := by
  rw [show r.X+r.Y=2*r.c by unfold X Y;ring]
  simpa [hc] using (v2 hv).mul (r.cval h hv)

theorem half (h : D.Input A B C) (hv : Normal v 2) (hc : m 2 C=0) (ha : m 2 A=1) :
    Eqv v r.X (1/2) ∧ Eqv v r.Y (1/2) := by
  obtain ⟨u,w,hu,hw,h₁,h₂,h₃⟩ := r.factors h hv
  have he := hu.two_point hw (r.mid h hv hc)
  norm_num [e₂] at he
  rcases he with ⟨e,_⟩|⟨e,f⟩|⟨e,f⟩
  · exact ⟨hu.shift (by linarith),hw.shift (by linarith)⟩
  · linarith
  · linarith

theorem split (h : D.Input A B C) (hv : Normal v q) (hc : m q C=0) (ha : 3≤m q A) :
    (Eqv v r.X (m q A-e₂ q) ∧ Eqv v r.Y (e₂ q)) ∨
    (Eqv v r.Y (m q A-e₂ q) ∧ Eqv v r.X (e₂ q)) := by
  obtain ⟨u,w,hu,hw,_,_,h₃⟩ := r.factors h hv
  have he := (e2bounds q).2
  rcases hu.two_point hw (r.mid h hv hc) with ⟨e,f⟩|⟨e,_⟩|⟨e,_⟩
  · linarith
  · exact .inr ⟨hw.shift (by linarith),hu.shift e⟩
  · exact .inl ⟨hu.shift (by linarith),hw.shift e⟩

theorem row_deep (h : D.Input A B C) (hv : Normal v q) (hc : m q C=0)
    (ha : 3≤m q A) : e₂ q/3≤r.row v := by
  have he := (e2bounds q).2
  rcases r.split h hv hc ha with ⟨hx,hy⟩|⟨hy,hx⟩
  · simpa only [min_eq_right (by linarith : e₂ q≤m q A-e₂ q)] using r.row_ge hv hx hy
  · simpa only [min_eq_left (by linarith : e₂ q≤m q A-e₂ q)] using r.row_ge hv hx hy

theorem outside (h : D.Input A B C) (hv : Normal v q) (h₃ : q≠3) (ha : m q A=0) :
    r.row v=0 := by
  have sc := normal_at hv
  unfold At at sc
  rw [ite_eq_right h₃] at sc
  obtain ⟨hx,hy⟩ := r.units h hv ha
  have hr : Eqv v r.R 0 := by simpa using (r.sides hx hy).2
  have hu : Eqv v ((r.z-r.z^2)*r.R) 0 := by simpa using ((eisen r.hz).rho sc).mul hr
  have hw := (cube_unit v (eisen r.hz).right).ge
  have h₁ : Ge v r.rowX (r.row v) := Eq.trans_le (r.actual h hv).symm (min_le_left _ _)
  have h₂ : Ge v r.rowY (r.row v) := Eq.trans_le (r.actual h hv).symm (min_le_right _ _)
  have he := h₂.sub ((hw.mul h₁).down (by simp))
  rw [show r.rowY-r.z^2*r.rowX=(r.z-r.z^2)*r.R by unfold rowY rowX;ring] at he
  exact le_antisymm (he.bound hu) (r.row_nonneg h hv)

end FC.Fibre.D.Root
#print axioms FC.Fibre.D.Root.row_deep
#print axioms FC.Fibre.D.Root.outside
