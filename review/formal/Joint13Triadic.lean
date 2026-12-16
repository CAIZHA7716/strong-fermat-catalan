import Joint13Transport
import Joint13Patterns

/-! The four ternary patterns at weight zero. No finiteness assumption
on the derivative is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FC.Thirteen.Zone
open Jet Fibre.ATG.Local FC.Positive
variable {A E : Type} [CommRing A] [Field E] [IsDomain A]
    {v : Val E} {p : Period A 3 v} {r : Chart p} {d : ℝ} {t : Template 3}
    (h : Zone r 0 (1/2)) (ht : r.Represents t) (hd : Ge v r.D (-d)) (hh : 1/2≤d)

include h ht hd hh in
theorem triadic120 : (1-d)/3 ≤ score t (1,2,0) 0 := by
  have hm : (1,2,0)∈patterns := by decide
  have hl := h.low ht hm (by decide)
  have hp := h.pair ht hm (by decide) rfl hd
  norm_num [score,Finset.sum_range_succ,full] at hl hp ⊢
  rcases hp with hj|hj <;> linarith

include h ht in
theorem triadic110 : 1/6 ≤ score t (1,1,0) 0 := by
  have hm : (1,1,0)∈patterns := by decide
  have hl := h.low ht hm (by decide)
  have hp := h.first ht hm (by decide) (by decide)
  norm_num [score,Finset.sum_range_succ,full] at hl hp ⊢
  linarith

include h ht hd hh in
theorem triadic210 : 1/3-d ≤ score t (2,1,0) 0 := by
  have hm : (2,1,0)∈patterns := by decide
  have hl := h.bound_210 ht hm rfl (by decide) hd
  norm_num [score,Finset.sum_range_succ,pairJ] at hl ⊢
  rcases hl with hj|hj|hj|hj <;> linarith

include h ht hd hh in
theorem triadic200 : -d ≤ score t (2,0,0) 0 := by
  have hm : (2,0,0)∈patterns := by decide
  have hl := h.low_two ht hm rfl hd
  norm_num [score,Finset.sum_range_succ] at hl ⊢
  rcases hl with hj|hj <;> linarith

end FC.Thirteen.Zone
#print axioms FC.Thirteen.Zone.triadic120
#print axioms FC.Thirteen.Zone.triadic110
#print axioms FC.Thirteen.Zone.triadic210
#print axioms FC.Thirteen.Zone.triadic200
