import ATGLocal
import ThirteenProfile

/-! A normalized reading of the new profile on one actual chart.
The chart, bracket and derivative are shared by all occupied slots.
The direction charge is subtracted only after integration. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace FC.Thirteen
open Jet Fibre Fibre.ATG.Local
variable {K E : Type} [Field K] [Field E] {ν : Val K} {J : Lift ν E} {y : K}
    {q : ℕ} {w S g g' : ℝ}

def Reading (J : Lift ν E) (y : K) (q : ℕ) (w S g : ℝ) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (p : Period A q J.w)
    (r : Chart p) (t : Positive.Template q),
    q.Prime ∧ Eqv J.w (q:E) 1 ∧ r.Y=J.φ y ∧ r.D=J.φ y*J.L y ∧
      r.Represents t ∧ ((t.column u).amount w-S*w)/(Gain.mass u:ℝ)≤g

theorem Reading.of_chart {A : Type} [CommRing A] [IsDomain A] {p : Period A q J.w}
    {r : Chart p} {t : Positive.Template q} (hq : q.Prime) (hv : Eqv J.w (q:E) 1)
    (hY : r.Y=J.φ y) (hD : r.D=J.φ y*J.L y) (ht : r.Represents t)
    (hg : ((t.column u).amount w-S*w)/(Gain.mass u:ℝ)≤g) :
    Reading J y q w S g :=
  ⟨A,inferInstance,inferInstance,p,r,t,hq,hv,hY,hD,ht,hg⟩

theorem Reading.mono (h : Reading J y q w S g) (hg : g≤g') :
    Reading J y q w S g' := by
  obtain ⟨A,ra,da,p,r,t,hq,hv,hY,hD,ht,ha⟩ := h
  exact of_chart hq hv hY hD ht (ha.trans hg)

theorem Reading.zero (h : Reading J y q 0 S g) (hy : Ge ν y 0) :
    Zero.Reading J y u q g := by
  obtain ⟨A,ra,da,p,r,t,hq,hv,hY,hD,ht,ha⟩ := h
  have hr := (ht.rows (p.xi_ne hq hv) supported).outputs
  have hu := (ht.upper hq hv supported).pairs
  rw [hY,hD] at hr hu
  exact hr.zero (t.uniform _) hq hy hu (by simpa only [mul_zero,sub_zero] using ha)

theorem Reading.paid {dir : Test.Direction} (h : Reading J y q w (Test.cost dir) g) :
    Positive.Reading J y u q dir w g := by
  obtain ⟨A,ra,da,p,r,t,hq,hv,hY,hD,ht,ha⟩ := h
  have hr := (ht.rows (p.xi_ne hq hv) supported).outputs
  rw [hY,hD] at hr
  exact hr.active (t.uniform _) le_rfl ha

end FC.Thirteen
#print axioms FC.Thirteen.Reading.of_chart
#print axioms FC.Thirteen.Reading.mono
#print axioms FC.Thirteen.Reading.zero
#print axioms FC.Thirteen.Reading.paid
