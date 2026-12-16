import ThirteenScalar

/-! The numerical rows are tied to the local contact orders here.
Neither an average nor a lower bound on the gain is assumed. -/
set_option autoImplicit false
noncomputable section
namespace FC.Thirteen
open Jet Fibre Fibre.Test Gain

variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {z w x : K} {q b : ℕ} {g e r : ℝ} {l : Bool}

theorem Joint.two (h : Joint j q z w x (menu b) g) (hp : q.Prime)
    (he : 0≤e) (hy : Located j z x l 2 1) :
    duo dyadicRow stepRow u 0 0 .short .long l g e := by
  apply h.columns.active hp supported hy (Or.inl rfl)
  all_goals cases l <;> norm_num [wt,line,dyadicRow,stepRow] <;> linarith

theorem Joint.regular (h : Joint j q z w x (menu b) g) (hp : q.Prime)
    (he : 0≤e) (hr : 0≤r) (hb : r=(b:ℝ)-7 ∨ r=(b:ℝ)-3)
    (hy : Located j z x l (3+r) (3+r-1)) :
    duo regularRow stepRow u r 0 .short .long l g e := by
  have ha : menu b l (wt regularRow stepRow r l) := by
    rcases hb with rfl|rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  apply h.columns.active hp supported hy ha
  all_goals cases l <;> norm_num [wt,line,regularRow,stepRow] <;> linarith

theorem Joint.three (h : Joint j q z w x (menu b) g) (hp : q.Prime)
    (he : (if l then 0 else 1/2)≤e) (hb : 3≤(b:ℝ))
    (hy : Located j z x l (b-3/2+(if l then 1 else 0)) (b-3/2+(if l then 1 else 0)-1)) :
    duo triRow stepRow u ((b:ℝ)-3) (1/2) .short .long l g e := by
  apply h.columns.active hp supported hy (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _ _ _ _ _ he
  all_goals cases l <;> norm_num [wt,line,triRow,stepRow] <;> linarith

end FC.Thirteen
#print axioms FC.Thirteen.Joint.two
#print axioms FC.Thirteen.Joint.regular
#print axioms FC.Thirteen.Joint.three
