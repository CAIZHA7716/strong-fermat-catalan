import ATGGlobalFlags

/-! A single rational flag is represented by either of its
primitive integral rows. The determinant estimate uses the actual
special linear matrix before taking logarithms. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.ATG.H
open Matrix
variable {a b c d : ℤ × ℤ}

def cross (a b : ℤ × ℤ) := a.1*b.2-a.2*b.1

def Basis (a b : ℤ × ℤ) := cross a b=1 ∨ cross a b= -1

theorem Basis.ne (h : Basis a b) : a.1≠0 ∨ a.2≠0 := by
  by_contra! ha
  simp [Basis,cross,ha] at h

theorem Basis.sign (h : Basis a b) (h' : Basis c d) (he : cross a c=0) :
    c=a ∨ c= -a := by
  have hh : cross a d * cross c b=cross a b * cross c d := by
    unfold cross at *
    linear_combination -(b.1*d.2-b.2*d.1)*he
  have hk : cross c b=1 ∨ cross c b= -1 := by
    have hi : IsUnit (cross a d * cross c b) := by
      rw [hh]
      exact (Int.isUnit_iff.mpr h).mul (Int.isUnit_iff.mpr h')
    exact Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right hi)
  have h₁ : cross a b * c.1=cross c b * a.1 := by
    unfold cross at *
    linear_combination b.1*he
  have h₂ : cross a b * c.2=cross c b * a.2 := by
    unfold cross at *
    linear_combination b.2*he
  rcases h with h|h <;> rcases hk with hk|hk <;>
    simp only [h,hk,one_mul,neg_one_mul] at h₁ h₂
  · exact .inl (Prod.ext h₁ h₂)
  · exact .inr (Prod.ext h₁ h₂)
  · exact .inr (Prod.ext (neg_eq_iff_eq_neg.mp h₁) (neg_eq_iff_eq_neg.mp h₂))
  · exact .inl (Prod.ext (neg_inj.mp h₁) (neg_inj.mp h₂))

theorem wedge (g : Metric) (A B X Y : ℂ) :
    applied g A B 0*applied g X Y 1 - applied g A B 1*applied g X Y 0=A*Y-B*X := by
  have h := (matrix g).prop
  rw [det_fin_two] at h
  have hh := congrArg Complex.ofReal h
  push_cast at hh
  simp [applied,vecMul_apply,dotProduct,Fin.sum_univ_two]
  linear_combination (A*Y-B*X)*hh

theorem norm_wedge (g : Metric) (A B X Y : ℂ) :
    ‖A*Y-B*X‖ ≤ ‖applied g A B‖ * ‖applied g X Y‖ := by
  rw [←wedge g]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two,Fin.sum_univ_two]
  linear_combination sq_nonneg
    (‖applied g A B 0‖*‖applied g X Y 0‖-‖applied g A B 1‖*‖applied g X Y 1‖)

theorem log_wedge (g : Metric) {A B X Y : ℂ} (h : A*Y-B*X≠0) :
    Real.log ‖A*Y-B*X‖ ≤ metricLog g A B + Real.log ‖applied g X Y‖ := by
  have hp := norm_pos_iff.mpr h
  have he := norm_wedge g A B X Y
  have hn := mul_ne_zero_iff.mp (hp.trans_le he).ne'
  rw [←norm_eq,←Real.log_mul hn.1 hn.2]
  exact Real.log_le_log hp he

theorem line_neg (g : Metric) (a : ℤ × ℤ) : line g (-a)=line g a := by
  have he : applied g (↑(-a).1) (↑(-a).2)= -applied g a.1 a.2 := by
    ext i
    simp [applied,vecMul_apply,dotProduct,Fin.sum_univ_two]
    exact add_comm _ _
  rw [line,line,←norm_eq,←norm_eq,he,norm_neg]

theorem line_pair (g : Metric) (h : cross a c≠0) : -line g a ≤ line g c := by
  have he : ((cross a c:ℤ):ℂ)=a.1*(c.2:ℂ)-a.2*(c.1:ℂ) := by
    simp [cross]
  have hn : (a.1:ℂ)*c.2-a.2*c.1≠0 := by rw [←he];exact_mod_cast h
  have hh := log_wedge g hn
  rw [←he,Complex.norm_intCast,norm_eq] at hh
  have ha : (1:ℝ) ≤ |(cross a c:ℝ)| := by
    exact_mod_cast (show (1:ℤ)≤|cross a c| from Int.one_le_abs h)
  rw [neg_le_iff_add_nonneg']
  exact (Real.log_nonneg ha).trans hh

end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.Basis.sign
#print axioms FC.Fibre.ATG.H.log_wedge
#print axioms FC.Fibre.ATG.H.line_pair
