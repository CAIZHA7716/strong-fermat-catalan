import ATGLocal
import ATGEisen

/-! Carry the full chart at every selected column. The profile is a
parameter. This allows the same selection on arbitrary supported
unions of single and double layers. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Fibre.Marked
open Jet Fibre Fibre.ATG.Local
variable {K E : Type} [Field K] [Field E] {ν : Val K} {J : Lift ν E} {y : K}
    {q : ℕ} {w S g g' : ℝ}

variable {P : Gain.Profile}

def Reading (P : Gain.Profile) (J : Lift ν E) (y : K) (q : ℕ) (w S g : ℝ) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (p : Period A q J.w)
    (r : Chart p) (t : Positive.Template q),
    q.Prime ∧ Eqv J.w (q:E) 1 ∧ r.Y=J.φ y ∧ r.D=J.φ y*J.L y ∧
      r.Represents t ∧ ((t.column P).amount w-S*w)/(Gain.mass P:ℝ)≤g

theorem Reading.of_chart {A : Type} [CommRing A] [IsDomain A] {p : Period A q J.w}
    {r : Chart p} {t : Positive.Template q} (hq : q.Prime) (hv : Eqv J.w (q:E) 1)
    (hY : r.Y=J.φ y) (hD : r.D=J.φ y*J.L y) (ht : r.Represents t)
    (hg : ((t.column P).amount w-S*w)/(Gain.mass P:ℝ)≤g) :
    Reading P J y q w S g :=
  ⟨A,inferInstance,inferInstance,p,r,t,hq,hv,hY,hD,ht,hg⟩

theorem Reading.mono (h : Reading P J y q w S g) (hg : g≤g') :
    Reading P J y q w S g' := by
  obtain ⟨A,ra,da,p,r,t,hq,hv,hY,hD,ht,ha⟩ := h
  exact of_chart hq hv hY hD ht (ha.trans hg)

theorem Reading.zero (hp : Positive.Supported P) (h : Reading P J y q 0 S g) (hy : Ge ν y 0) :
    Zero.Reading J y P q g := by
  obtain ⟨A,ra,da,p,r,t,hq,hv,hY,hD,ht,ha⟩ := h
  have hr := (ht.rows (p.xi_ne hq hv) hp).outputs
  have hu := (ht.upper hq hv hp).pairs
  rw [hY,hD] at hr hu
  exact hr.zero (t.uniform _) hq hy hu (by simpa only [mul_zero,sub_zero] using ha)

theorem Reading.paid (hp : Positive.Supported P) {dir : Test.Direction} (h : Reading P J y q w (Test.cost dir) g) :
    Positive.Reading J y P q dir w g := by
  obtain ⟨A,ra,da,p,r,t,hq,hv,hY,hD,ht,ha⟩ := h
  have hr := (ht.rows (p.xi_ne hq hv) hp).outputs
  rw [hY,hD] at hr
  exact hr.active (t.uniform _) le_rfl ha

end FC.Fibre.Marked
#print axioms FC.Fibre.Marked.Reading.zero
#print axioms FC.Fibre.Marked.Reading.paid
