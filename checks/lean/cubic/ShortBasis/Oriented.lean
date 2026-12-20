import Scalar

namespace SFC3.ShortBasis
noncomputable section

structure Data (σ U V S T X Y x y D g : ℝ) : Prop where
  det : |U*T-V*S| = D
  g_pos : 0 < g
  large : 5*g^2 ≤ D
  short : 4*(U^2+V^2) ≤ 5*D
  y_ge : 1 ≤ y
  targetX : X = x*U+y*S
  targetY : Y = x*V+y*T
  value : |F σ X Y| = g*D

variable {σ U V S T X Y x y D g R : ℝ}

theorem Data.D_pos (h : Data σ U V S T X Y x y D g) : 0 < D :=
  lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos h.g_pos 2)) h.large

theorem Data.area (h : Data σ U V S T X Y x y D g) :
    |U*Y-V*X| = y*D := by
  have he : U*Y-V*X = y*(U*T-V*S) := by rw [h.targetX,h.targetY]; ring
  rw [he,abs_mul,h.det,abs_of_nonneg (zero_le_one.trans h.y_ge)]

theorem Data.radius_sq (h : Data σ U V S T X Y x y D g) (hn : R^2 = X^2+Y^2) :
    4*D ≤ 5*R^2 := by
  have hd : D ≤ |U*Y-V*X| := by
    rw [h.area]
    exact le_mul_of_one_le_left h.D_pos.le h.y_ge
  have hd2 := pow_le_pow_left₀ h.D_pos.le hd 2
  rw [sq_abs] at hd2
  have he : (U*Y-V*X)^2 + (U*X+V*Y)^2 = (U^2+V^2)*R^2 := by rw [hn]; ring
  apply le_of_mul_le_mul_left _ h.D_pos
  linarith only [hd2,he,sq_nonneg (U*X+V*Y),
    mul_le_mul_of_nonneg_right h.short (sq_nonneg R)]

theorem Data.estimates (h : Data σ U V S T X Y x y D g)
    (hr : 0 ≤ R) (hn : R^2 = X^2+Y^2) :
    2*g ≤ R ∧ 4*|V| ≤ 5*R ∧ 8*|F σ X Y| ≤ 5*R^3 := by
  have hd := h.radius_sq hn
  have hg : 2*g ≤ R := by nlinarith only [hd,h.large,hr,h.g_pos]
  refine ⟨hg,?_,?_⟩
  · nlinarith only [hd,h.short,sq_nonneg U,hr,abs_nonneg V,sq_abs V]
  · rw [h.value]
    linarith only [mul_le_mul_of_nonneg_right hg h.D_pos.le,
      mul_le_mul_of_nonneg_right hd hr]

theorem Data.dominates (h : Data σ U V S T X Y x y D g)
    (hr : 0 ≤ R) (hn : R^2 = X^2+Y^2) (hs : Sector σ X R) :
    4*y*|X| < |U| := by
  obtain ⟨hg,hv,hf⟩ := h.estimates hr hn
  have hp : 0 < R := by linarith only [hg,h.g_pos]
  have hx : 0 < |X| := by
    apply abs_pos.mpr
    intro hx
    have he := h.value
    rw [hx,show F σ 0 Y = 0 by unfold F; ring,abs_zero] at he
    exact (mul_pos h.g_pos h.D_pos).ne he
  have hl := value_lower hp hn hs hf
  rw [h.value] at hl
  have hD : 11*|X| * R ≤ 2*D := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hl,mul_le_mul_of_nonneg_right hg h.D_pos.le]
  have hy : |Y| ≤ R := by nlinarith only [hn,sq_nonneg X,sq_abs Y,hr,abs_nonneg Y]
  have htri : y*D ≤ |U| * R + |V| * |X| := by
    rw [← h.area]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _)) le_rfl
  apply lt_of_mul_lt_mul_right _ hr
  have hz := mul_pos hx hp
  linarith only [mul_le_mul_of_nonneg_left hD (zero_le_one.trans h.y_ge),
    htri,mul_le_mul_of_nonneg_right hv hx.le,
    mul_le_mul_of_nonneg_right h.y_ge hz.le,hz]

theorem oriented (h : Data σ U V S T X Y x y D g)
    (hr : 0 ≤ R) (hn : R^2 = X^2+Y^2) (hs : Sector σ X R) :
    U ≠ 0 ∧ F σ (U*(-S/U)+S) (V*(-S/U)+T) = 0 ∧ 4*y^2*|x/y-(-S/U)| < 1 := by
  have hu := h.dominates hr hn hs
  have hy : 0 < y := zero_lt_one.trans_le h.y_ge
  have hu' : 0 < |U| := lt_of_le_of_lt (by positivity) hu
  have hnz := abs_pos.mp hu'
  have he : x/y-(-S/U) = X/(y*U) := by rw [h.targetX]; field_simp; ring
  refine ⟨hnz,?_,?_⟩
  · rw [show U*(-S/U)+S = 0 by field_simp; ring]
    simp [F]
  · rw [he,abs_div,abs_mul,abs_of_pos hy,← mul_div_assoc]
    apply (div_lt_iff₀ (mul_pos hy hu')).mpr
    linarith only [mul_lt_mul_of_pos_left hu hy]

end
end SFC3.ShortBasis
