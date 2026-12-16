import ThirteenRules

/-! Per-flag lower bounds in the units used for averaging. -/
set_option autoImplicit false
noncomputable section
namespace FC.Thirteen
open Jet Fibre Fibre.Test

variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {z w x : K} {q b : ℕ} {g e r : ℝ} (l : Bool)

theorem Joint.readTwo (h : Joint j q z w x (menu b) g) (hp : q.Prime)
    (he : 0≤e) (hy : Located j z x l 2 1) : twoPay l ≤ g+e := by
  have hh := h.two hp he hy
  simpa only [twoPay,factor] using duo_bound hh

theorem Joint.readRegular (h : Joint j q z w x (menu b) g) (hp : q.Prime)
    (he : 0≤e) (hr : 0≤r) (hb : r=(b:ℝ)-7 ∨ r=(b:ℝ)-3)
    (hy : Located j z x l (3+r) (3+r-1)) : regPay r l ≤ g+e := by
  have hh := h.regular hp he hr hb hy
  simpa only [regPay,factor] using duo_bound hh

theorem Joint.readThree (h : Joint j q z w x (menu b) g) (hp : q.Prime)
    (he : (if l then 0 else 1/2)≤e) (hb : 3≤(b:ℝ))
    (hy : Located j z x l (b-3/2+(if l then 1 else 0)) (b-3/2+(if l then 1 else 0)-1)) :
    triPay ((b:ℝ)-3) l ≤ g+e := by
  have hh := h.three hp he hb hy
  simpa only [triPay,factor] using duo_bound hh

end FC.Thirteen
#print axioms FC.Thirteen.Joint.readThree
