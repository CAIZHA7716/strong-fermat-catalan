import ColumnUse

/-! The numerical rows are tied to the local contact orders here.
Neither an average nor a lower bound on the gain is assumed. -/
set_option autoImplicit false
noncomputable section
namespace FC.Jet
open Fibre Fibre.Test Gain

variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {z w x : K} {q b : ℕ} {g e r : ℝ} {l : Bool}

theorem Columns.two (h : Columns j f q z w x (menu24 b) g) (hp : q.Prime)
    (he : 0≤e) (hy : Located j z x l 2 1) :
    duo two24 step24 f 0 0 .short .long l g e := by
  apply h.active hp Positive.supported_f hy (Or.inl rfl)
  all_goals cases l <;> norm_num [wt,line,two24,step24] <;> linarith

theorem Columns.regular (h : Columns j f q z w x (menu24 b) g) (hp : q.Prime)
    (he : 0≤e) (hr : 0≤r) (hb : r=(b:ℝ)-7 ∨ r=(b:ℝ)-3)
    (hy : Located j z x l (3+r) (3+r-1)) :
    duo regular24 step24 f r 0 .short .long l g e := by
  have ha : menu24 b l (wt regular24 step24 r l) := by
    rcases hb with rfl|rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  apply h.active hp Positive.supported_f hy ha
  all_goals cases l <;> norm_num [wt,line,regular24,step24] <;> linarith

theorem Columns.three (h : Columns j f q z w x (menu24 b) g) (hp : q.Prime)
    (he : (if l then 0 else 1/2)≤e) (hb : 3≤(b:ℝ))
    (hy : Located j z x l (b-3/2+(if l then 1 else 0)) (b-3/2+(if l then 1 else 0)-1)) :
    duo three24 step24 f ((b:ℝ)-3) (1/2) .short .long l g e := by
  apply h.active hp Positive.supported_f hy (Or.inr (Or.inr (Or.inr rfl))) _ _ _ _ _ he
  all_goals cases l <;> norm_num [wt,line,three24,step24] <;> linarith

end FC.Jet
#print axioms FC.Jet.Columns.two
#print axioms FC.Jet.Columns.regular
#print axioms FC.Jet.Columns.three
