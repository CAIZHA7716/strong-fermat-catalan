import PowerError

namespace SFC3.ArcBound

/-- The distinguished linear term in Y, followed by all remaining terms. -/
def quartic (c : ℤ) (F : Form 4) : Form 4 := ⟨3,0,1,c,rfl⟩ :: F
def margin (F : Form 4) (c D : ℤ) (V : List ℤ) :=
  |c| * D^3 - weight F D (max (norm V) D)
def residual (F : Form 4) (c D U : ℤ) (V R : List ℤ) :=
  -((-norm R) / (margin F c D V * U^4))

variable {F : Form 4} {c D U : ℤ} {V R : List ℤ} {X Y t : ℝ}

theorem ceiling_bound (a b : ℤ) (hb : 0 < b) : a ≤ b * -((-a)/b) := by
  have h := Int.emod_add_mul_ediv (-a) b
  have he := Int.emod_nonneg (-a) hb.ne'
  linarith only [h,he]

theorem quartic_eval (F : Form 4) (c : ℤ) (x y z : ℝ) :
    ev (quartic c F) x y z = c*x^3*z + ev F x y z := by
  simp [quartic,ev_cons,Term.atXYZ]

theorem residual_lower (hd : 0 < D) (ht : |t| ≤ 1) (hx : |X| ≤ 1) (hy : |Y| ≤ 1)
    (root : ev (quartic c F) 1 X Y = 0) :
    (margin F c D V:ℝ)*|(D:ℝ)*Y - val t V| ≤
      |ev (quartic c F) (D:ℝ) (D*X) (val t V)| := by
  let M := max (norm V) D
  have hD : (0:ℝ) < D := by exact_mod_cast hd
  have h₁ : |(D:ℝ)| ≤ (D:ℝ) := (abs_of_pos hD).le
  have h₂ : |(D:ℝ)*X| ≤ (D:ℝ) := by
    rw [abs_mul,abs_of_pos hD]
    exact mul_le_of_le_one_right hD.le hx
  have h₃ : |(D:ℝ)*Y| ≤ (M:ℝ) := by
    rw [abs_mul,abs_of_pos hD]
    exact (mul_le_of_le_one_right hD.le hy).trans (by exact_mod_cast le_max_right (norm V) D)
  have h₄ : |val t V| ≤ (M:ℝ) :=
    (val_bound ht V).trans (by exact_mod_cast le_max_left (norm V) D)
  have err := form_error F h₁ h₂ h₃ h₄ le_rfl
  have hroot := scale (quartic c F) (D:ℝ) 1 X Y
  rw [root,mul_zero,mul_one,quartic_eval] at hroot
  have hdiff :
      (c:ℝ)*D^3*((D:ℝ)*Y-val t V) =
        -(ev F (D:ℝ) (D*X) (D*Y)-ev F (D:ℝ) (D*X) (val t V)) -
        ev (quartic c F) (D:ℝ) (D*X) (val t V) := by
    rw [quartic_eval]
    linear_combination hroot
  have hab := abs_sub (-(ev F (D:ℝ) (D*X) (D*Y)-ev F (D:ℝ) (D*X) (val t V)))
    (ev (quartic c F) (D:ℝ) (D*X) (val t V))
  rw [← hdiff,abs_neg,abs_mul,abs_mul,abs_of_pos (pow_pos hD _)] at hab
  rw [margin,Int.cast_sub,Int.cast_mul,Int.cast_abs,Int.cast_pow]
  unfold M at err
  linarith only [hab,err]

theorem residual_spec (hd : 0 < D) (hu : 0 < U) (ht : |t| ≤ 1)
    (hx : |X| ≤ 1) (hy : |Y| ≤ 1) (root : ev (quartic c F) 1 X Y = 0)
    (hm : 0 < margin F c D V)
    (hr : val t R = cleared (quartic c F) (U:ℝ) (D:ℝ) (U*X) (val t V)) :
    |(D:ℝ)*Y - val t V| ≤ (residual F c D U V R:ℝ) := by
  have H : 0 < margin F c D V * U^4 := mul_pos hm (pow_pos hu 4)
  have hU : (0:ℝ) < U := by exact_mod_cast hu
  have he : (norm R:ℝ) ≤ (margin F c D V:ℝ)*(U:ℝ)^4*(residual F c D U V R:ℝ) := by
    unfold residual
    exact_mod_cast ceiling_bound (norm R) _ H
  have h := (val_bound ht R).trans he
  rw [hr,cleared_eval,abs_mul,abs_of_pos (pow_pos hU 4)] at h
  have hM : (0:ℝ) < margin F c D V := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (mul_pos hM (pow_pos hU 4))
  linarith only [h,mul_le_mul_of_nonneg_left
    (residual_lower (V := V) hd ht hx hy root) (pow_pos hU 4).le]

end SFC3.ArcBound
