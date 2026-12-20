import Rotation

namespace SFC3.Bands
open ShortBasis
noncomputable section

variable {σ U V S T X Y x y D g R K : ℝ}

theorem area_bound (h : Data σ U V S T X Y x y D g) (hn : R^2 = X^2+Y^2) :
    4*y^2*D ≤ 5*R^2 := by
  have he : (U*Y-V*X)^2 + (U*X+V*Y)^2 = (U^2+V^2)*R^2 := by rw [hn]; ring
  have hd := congrArg (fun z : ℝ => z^2) h.area
  simp only [sq_abs] at hd
  apply le_of_mul_le_mul_left _ h.D_pos
  linarith only [hd,he,sq_nonneg (U*X+V*Y),
    mul_le_mul_of_nonneg_right h.short (sq_nonneg R)]

theorem radius_bound (h : Data σ U V S T X Y x y D g)
    (hr : 0 ≤ R) (hn : R^2 = X^2+Y^2) (hk : 5*K^2*g^2 ≤ 4*D) : K*g*y ≤ R := by
  have hsq : (K*g*y)^2 ≤ R^2 := by
    linarith only [area_bound h hn,mul_le_mul_of_nonneg_right hk (sq_nonneg y)]
  nlinarith only [hr,hsq]

theorem projection (h : Data σ U V S T X Y x y D g)
    (hr : 0 ≤ R) (hn : R^2 = X^2+Y^2) (hs : Sector σ X R) :
    2*y*R*|X| < g*|U| := by
  obtain ⟨hg,hv,hf⟩ := h.estimates hr hn
  have hp : 0 < R := by linarith only [hg,h.g_pos]
  have hy := zero_lt_one.trans_le h.y_ge
  have hx : 0 < |X| := by
    apply abs_pos.mpr
    intro hx
    have he := h.value
    rw [hx,show F σ 0 Y = 0 by unfold F; ring,abs_zero] at he
    exact (mul_pos h.g_pos h.D_pos).ne he
  have hl := value_lower hp hn hs hf
  rw [h.value] at hl
  have hY : |Y| ≤ R := by nlinarith only [hn,sq_nonneg X,sq_abs Y,hr,abs_nonneg Y]
  have htri : y*D ≤ |U| * R + |V| * |X| := by
    rw [← h.area]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hY (abs_nonneg _)) le_rfl
  have h1 : 11*y*R*|X| ≤ 4*g*|U| + 5*g*|X| := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left hl hy.le,
      mul_le_mul_of_nonneg_left htri h.g_pos.le,
      mul_le_mul_of_nonneg_right hv (mul_nonneg h.g_pos.le hx.le)]
  have h2 : 5*g < 3*y*R := by
    linarith only [hg,h.g_pos,mul_le_mul_of_nonneg_right h.y_ge hr]
  linarith only [h1,mul_lt_mul_of_pos_right h2 hx]

theorem oriented_rate (h : Data σ U V S T X Y x y D g)
    (hr : 0 ≤ R) (hn : R^2 = X^2+Y^2) (hs : Sector σ X R)
    (hk : 5*K^2*g^2 ≤ 4*D) :
    F σ (U*(-S/U)+S) (V*(-S/U)+T) = 0 ∧ 2*K*y^3*|x/y-(-S/U)| < 1 := by
  obtain ⟨hu,root,_⟩ := oriented h hr hn hs
  have hy := zero_lt_one.trans_le h.y_ge
  have hw : 2*K*y^2*|X| < |U| := by
    apply lt_of_mul_lt_mul_left _ h.g_pos.le
    linarith only [projection h hr hn hs,
      mul_le_mul_of_nonneg_right (radius_bound h hr hn hk) (mul_nonneg hy.le (abs_nonneg X))]
  refine ⟨root,?_⟩
  have he : x/y-(-S/U) = X/(y*U) := by rw [h.targetX]; field_simp; ring
  rw [he,abs_div,abs_mul,abs_of_pos hy,← mul_div_assoc]
  apply (div_lt_iff₀ (mul_pos hy (abs_pos.mpr hu))).mpr
  linarith only [mul_lt_mul_of_pos_left hw hy]

/-- The approximation estimate alone does not require the lower bound K ≥ 2. -/
theorem cubic_rate (h : Data σ U V S T X Y x y D g) (hs : σ = 1 ∨ σ = -1)
    (hk : 5*K^2*g^2 ≤ 4*D) :
    ∃ α : ℝ, F σ (U*α+S) (V*α+T) = 0 ∧ 2*K*y^3*|x/y-α| < 1 := by
  let R := Real.sqrt (X^2+Y^2)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hn : R^2 = X^2+Y^2 := Real.sq_sqrt (by positivity)
  by_cases sec : Sector σ X R
  · exact ⟨_,oriented_rate h hr hn sec hk⟩
  have he : σ = -1 := hs.resolve_left (fun e => sec (Or.inl e))
  subst σ
  have hb : R < 2*|X| := lt_of_not_ge (fun le => sec (Or.inr ⟨rfl,le⟩))
  obtain ⟨q,hq,hq'⟩ := angle hr hn hb
  obtain ⟨root,close⟩ := oriented_rate (h.rotate hq) hr
    (hn.trans (rotate_norm hq X Y).symm) (Or.inr ⟨rfl,hq'⟩) hk
  rw [rotate_line hq] at root
  exact ⟨_,root,close⟩

def H (σ X Y : ℝ) := Y^2-σ*X^2

theorem hessian_bounds (h : Data σ U V S T X Y x y D g) (hs : σ = 1 ∨ σ = -1) :
    7*(X^2+Y^2) < 8*H σ X Y ∧ 7*y^2*D < 10*H σ X Y := by
  let R := Real.sqrt (X^2+Y^2)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hn : R^2 = X^2+Y^2 := Real.sq_sqrt (by positivity)
  obtain ⟨hg,_,hf⟩ := h.estimates hr hn
  have hp : 0 < R := by linarith only [hg,h.g_pos]
  have hh : 7*R^2 < 8*H σ X Y := by
    unfold H
    rcases hs with rfl|rfl
    · have hx := small_X hp hn (Or.inl rfl : Sector 1 X R) hf
      have hxx := pow_lt_pow_left₀ hx (by positivity) (by decide : (2:ℕ) ≠ 0)
      rw [mul_pow,sq_abs] at hxx
      linarith only [hn,hxx]
    · linarith only [hn,pow_pos hp 2]
  exact ⟨by rwa [← hn],by linarith only [hh,area_bound h hn]⟩

end
end SFC3.Bands
