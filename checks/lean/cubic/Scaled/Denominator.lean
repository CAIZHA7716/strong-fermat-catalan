import LatticeRoot

namespace SFC3.Scaled
open Normal ShortBasis
noncomputable section

variable {σ U V S T X Y x y D g B w : ℝ}

theorem sharp_gap (h : Data σ U V S T X Y x y D g) (hs : σ = 1 ∨ σ = -1) :
    121*y^4*(X^2+Y^2-Bands.H σ X Y) ≤ (if σ = 1 then 50*g^2 else 0) := by
  rcases hs with rfl|rfl
  · let R := Real.sqrt (X^2+Y^2)
    have hr : 0 ≤ R := Real.sqrt_nonneg _
    have hn : R^2 = X^2+Y^2 := Real.sq_sqrt (by positivity)
    obtain ⟨hg,_,hf⟩ := h.estimates hr hn
    have hp : 0 < R := by linarith only [hg,h.g_pos]
    have hv := value_lower hp hn (Or.inl rfl : Sector 1 X R) hf
    rw [h.value] at hv
    have hx : 11*y^2*|X| ≤ 5*g := by
      apply le_of_mul_le_mul_right _ h.D_pos
      linarith only [hv,mul_le_mul_of_nonneg_left (Bands.area_bound h hn) (abs_nonneg X)]
    have hx2 := pow_le_pow_left₀ (by positivity) hx 2
    rw [mul_pow,sq_abs] at hx2
    rw [ite_eq_left rfl,Bands.H]
    linarith only [hx2]
  · norm_num [Bands.H]
    apply le_of_eq
    ring

theorem area_column (h : Data σ U V S T X Y x y D g) :
    y^2*D^2 ≤ (U^2+V^2)*(X^2+Y^2) := by
  rw [← mul_pow,← h.area,sq_abs]
  linarith only [sq_nonneg (U*X+V*Y)]

/-- Every positive trial denominator w at most the true y must pass both inequalities. -/
theorem necessary (h : Data σ U V S T X Y x y D g) (hs : σ = 1 ∨ σ = -1)
    (hh : Bands.H σ X Y ≤ B-1) (hw : 0 ≤ w) (hle : w ≤ y) :
    49*D^2*w^4 < 100*B^2 ∧
    121*w^4*w^2*D^2 ≤ (U^2+V^2)*(121*w^4*(B-1)+(if σ = 1 then 50*g^2 else 0)) := by
  have hw2 := pow_le_pow_left₀ hw hle 2
  have hw4 := pow_le_pow_left₀ hw hle 4
  constructor
  · have hb : 7*w^2*D < 10*B := by
      linarith only [(Bands.hessian_bounds h hs).2,hh,mul_le_mul_of_nonneg_right hw2 h.D_pos.le]
    have hd := h.D_pos
    linarith only [pow_lt_pow_left₀ hb (by positivity) (by decide : (2:ℕ) ≠ 0)]
  · have hgap : 0 ≤ X^2+Y^2-Bands.H σ X Y := by
      unfold Bands.H
      rcases hs with rfl|rfl <;> linarith only [sq_nonneg X]
    have ht : 121*w^4*(X^2+Y^2) ≤
        121*w^4*(B-1)+(if σ = 1 then 50*g^2 else 0) := by
      linarith only [mul_le_mul_of_nonneg_right hw4 hgap,sharp_gap h hs,
        mul_le_mul_of_nonneg_left hh (show 0 ≤ w^4 by positivity)]
    have hu := (mul_le_mul_of_nonneg_right hw2 (sq_nonneg D)).trans (area_column h)
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ w^4 by positivity),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ U^2+V^2 by positivity)]

theorem Form.denominator_cutoff {d M m b : ℝ} {G : Cubic ℤ} {P : BasisMap ℝ} {N : BasisMap ℤ}
    (h : Form d G P) (grid : Grid d P N M m g) (hy : 1 ≤ y)
    (hf : |G.real.eval (N.real.fst x y) (N.real.snd x y)| = m)
    (hh : G.real.H (N.real.fst x y) (N.real.snd x y) = -b)
    (hb : -b ≤ B-1) (hw : 0 ≤ w)
    (cut : 100*B^2 ≤ 49*(|d| * M^2)*w^4 ∨
      Q d P N.p N.u*(121*w^4*(B-1)+(if 0 < d then 50*g^2 else 0)) <
        121*w^4*w^2*(|d| * M^2)) : y < w := by
  by_contra! hle
  have data := h.data grid hy hf
  rw [h.frame_H N x y] at hh
  have he : s d = 1 ↔ 0 < d := by by_cases hd : 0 < d <;> norm_num [s,hd]
  have hn := necessary data (sign d) (hh.trans_le hb) hw hle
  rw [area_sq,if_congr he rfl rfl] at hn
  rcases cut with hc|hc
  · exact (not_lt_of_ge hc) hn.1
  · exact (not_lt_of_ge hn.2) hc

end
end SFC3.Scaled
