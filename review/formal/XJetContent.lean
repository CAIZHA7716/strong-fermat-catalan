import XJetOrbit

/-! The finite correction at each mark is the actual content of the
homogeneous row plus v(C)/12. This also retains the half-unit in the
short active chart at three. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.X
open Jet

def saved (C q : ℕ) (d : ℝ) := d+ν q C/12
def activeCredit (q : ℕ) (l : Bool) := e₂ q/6+feeAt (e₃ q) l

variable {K E : Type} [Field K] [Field E] [CharZero K] {v : Val K}
  {n A B C q : ℕ} {t : K} {d : ℝ} {l : Bool}

namespace Marked
variable (r : Marked K A B C)

theorem save (h : Input n A B C) (hv : Normal v q) (hd : r.content v=↑d) :
    0≤saved C q d := by
  have ht : Ge v r.p.t (-(ν q C/4)) :=
    (r.p.tVal h hv).ge.down (by linarith only [Octic.m_nonneg q B])
  have h1 := (val_one v).ge.down (by linarith only [Octic.m_nonneg q C] : -(ν q C/4)≤0)
  have hh := WithTop.coe_le_coe.mp ((r.lower h (h1.sub ht) (h1.add ht)).trans hd.le)
  unfold saved
  linarith only [hh]

theorem save_low (h : Input n A B C) (hv : Normal v 2) (ha : ν 2 A=1)
    (hd : r.content v=↑d) : 1/12≤saved C 2 d := by
  obtain ⟨hl,hr⟩ := r.p.quarter h hv ha
  have hh := WithTop.coe_le_coe.mp ((r.lower h hl.ge hr.ge).trans hd.le)
  unfold saved
  linarith only [hh,Octic.m_nonneg 2 C]

theorem save_off (h : Input n A B C) (ha : 3+e₂ q≤ν q A) (ht : Deep v q (ν q A) t)
    (he : r.p.t=t ∨ r.p.t= -t) (hd : r.content v=↑d) : e₂ q/3≤saved C q d := by
  have h1 := ht.minus.ge.down (by linarith only [radius_ge ha,Octic.e_le q] : e₂ q≤radius q (ν q A))
  have h2 := ht.plus.ge
  have hh : ↑(e₂ q/3)≤r.content v := by
    apply r.lower h
    · rcases he with e|e
      · rw [e];exact h1
      · rw [e,sub_neg_eq_add];exact h2
    · rcases he with e|e
      · rw [e];exact h2
      · rw [e,←sub_eq_add_neg];exact h1
  have hs := WithTop.coe_le_coe.mp (hh.trans hd.le)
  unfold saved
  linarith only [hs,Octic.m_nonneg q C]

omit [CharZero K] in
theorem save_active (h : Input n A B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E)
    (ha : 3+e₂ q≤ν q A) (ht : Deep v q (ν q A) t)
    (he : r.p.t=turn l r.p.i*t) (hd : r.content v=↑d) : activeCredit q l≤saved C q d := by
  have hm : Eqv v r.μ (e₂ q/6) := by
    have hm3 : Eqv v (r.μ^3) (e₂ q/2) := by
      rw [r.hm];exact (r.p.turn_sides hv ha ht he).1
    exact (hm3.root (by decide)).shift (by push_cast;ring)
  have hg := (r.p.gap h hv hq j ha ht he r.hu).1
  obtain ⟨hx,hy⟩ := active_row hv r.hz (radius_ge ha) hg
  have hl : ↑(activeCredit q l)≤r.content v := by
    rw [content,r.xy.1,r.xy.2]
    exact le_min (hm.ge.mul hx) (hm.ge.mul hy)
  have hs := WithTop.coe_le_coe.mp (hl.trans hd.le)
  unfold saved
  linarith only [hs,Octic.m_nonneg q C]

end Marked
end FC.Fibre.X
#print axioms FC.Fibre.X.Marked.save_active
