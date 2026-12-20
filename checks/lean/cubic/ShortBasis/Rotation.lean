import Oriented

namespace SFC3.ShortBasis
noncomputable section

def rx (q X Y : ℝ) := (-X+q*Y)/2
def ry (q X Y : ℝ) := (-q*X-Y)/2

variable {σ U V S T X Y x y D g R q : ℝ}

theorem rotate_norm (hq : q^2 = 3) (X Y : ℝ) :
    (rx q X Y)^2+(ry q X Y)^2 = X^2+Y^2 := by
  unfold rx ry
  linear_combination (X^2+Y^2)/4 * hq

theorem rotate_det (hq : q^2 = 3) (U V S T : ℝ) :
    rx q U V * ry q S T - ry q U V * rx q S T = U*T-V*S := by
  unfold rx ry
  linear_combination (U*T-V*S)/4 * hq

theorem rotate_F (hq : q^2 = 3) (X Y : ℝ) :
    F (-1) (rx q X Y) (ry q X Y) = F (-1) X Y := by
  unfold F rx ry
  ring_nf
  simp only [show q^3 = q*3 by rw [pow_succ',hq],hq]
  ring

theorem rotate_line (hq : q^2 = 3) (U V S T α : ℝ) :
    F (-1) (rx q U V*α+rx q S T) (ry q U V*α+ry q S T) =
      F (-1) (U*α+S) (V*α+T) := by
  rw [← rotate_F hq (U*α+S) (V*α+T)]
  congr 1
  · unfold rx; ring
  · unfold ry; ring

theorem Data.rotate (h : Data (-1) U V S T X Y x y D g) (hq : q^2 = 3) :
    Data (-1) (rx q U V) (ry q U V) (rx q S T) (ry q S T)
      (rx q X Y) (ry q X Y) x y D g := by
  refine ⟨?_,h.g_pos,h.large,?_,h.y_ge,?_,?_,?_⟩
  · rw [rotate_det hq,h.det]
  · rw [rotate_norm hq]
    exact h.short
  · rw [h.targetX,h.targetY]
    unfold rx
    ring
  · rw [h.targetX,h.targetY]
    unfold ry
    ring
  · rw [rotate_F hq,h.value]

theorem angle_product (hq : q^2 = 3) (hn : R^2 = X^2+Y^2) :
    ((-X+q*Y)^2-R^2)*((-X+(-q)*Y)^2-R^2) = 4*Y^2*(Y^2-3*X^2) := by
  rw [hn]
  ring_nf
  simp only [show q^4 = 9 by rw [show 4 = 2*2 by rfl,pow_mul,hq]; norm_num,hq]
  ring

theorem angle (hr : 0 ≤ R) (hn : R^2 = X^2+Y^2) (h : R < 2*|X|) :
    ∃ q : ℝ, q^2 = 3 ∧ 2*|rx q X Y| ≤ R := by
  let q := Real.sqrt 3
  have hq : q^2 = 3 := Real.sq_sqrt (by norm_num)
  have hx := pow_le_pow_left₀ hr h.le 2
  rw [mul_pow,sq_abs] at hx
  have ht : Y^2-3*X^2 ≤ 0 := by linarith only [hx,hn]
  have hs := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*Y^2 by positivity) ht
  rw [← angle_product hq hn] at hs
  have convert (w : ℝ) (hw : (-X+w*Y)^2-R^2 ≤ 0) : 2*|rx w X Y| ≤ R := by
    have he : (2*|rx w X Y|)^2 ≤ R^2 := by
      rw [mul_pow,sq_abs,rx]
      linarith only [hw]
    nlinarith only [he,hr,abs_nonneg (rx w X Y)]
  by_cases ha : (-X+q*Y)^2-R^2 ≤ 0
  · exact ⟨q,hq,convert q ha⟩
  · refine ⟨-q,by rw [neg_sq,hq],convert _ ?_⟩
    by_contra! hb
    exact (not_lt_of_ge hs) (mul_pos (lt_of_not_ge ha) hb)

theorem Data.approx (h : Data σ U V S T X Y x y D g) (hs : σ = 1 ∨ σ = -1) :
    ∃ α : ℝ, F σ (U*α+S) (V*α+T) = 0 ∧ 4*y^2*|x/y-α| < 1 := by
  let R := Real.sqrt (X^2+Y^2)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hn : R^2 = X^2+Y^2 := Real.sq_sqrt (by positivity)
  by_cases sec : Sector σ X R
  · exact ⟨_,(oriented h hr hn sec).2⟩
  have he : σ = -1 := hs.resolve_left (fun e => sec (Or.inl e))
  subst σ
  have hb : R < 2*|X| := lt_of_not_ge (fun le => sec (Or.inr ⟨rfl,le⟩))
  obtain ⟨q,hq,hq'⟩ := angle hr hn hb
  have hn' := hn.trans (rotate_norm hq X Y).symm
  obtain ⟨_,root,close⟩ := oriented (h.rotate hq) hr hn' (Or.inr ⟨rfl,hq'⟩)
  rw [rotate_line hq] at root
  exact ⟨_,root,close⟩

/-- Root approximation with only real hypotheses, for either standard form. -/
theorem short_basis (hs : σ = 1 ∨ σ = -1) (hg : 0 < g)
    (hd : |U*T-V*S| = D) (large : 5*g^2 ≤ D) (short : 4*(U^2+V^2) ≤ 5*D)
    (hy : 1 ≤ y) (hf : |F σ (x*U+y*S) (x*V+y*T)| = g*D) :
    ∃ α : ℝ, F σ (U*α+S) (V*α+T) = 0 ∧ 4*y^2*|x/y-α| < 1 :=
  Data.approx ⟨hd,hg,large,short,hy,rfl,rfl,hf⟩ hs

/-- The same conclusion if the second coordinate is negative with magnitude at least one. -/
theorem short_basis_abs (hs : σ = 1 ∨ σ = -1) (hg : 0 < g)
    (hd : |U*T-V*S| = D) (large : 5*g^2 ≤ D) (short : 4*(U^2+V^2) ≤ 5*D)
    (hy : 1 ≤ |y|) (hf : |F σ (x*U+y*S) (x*V+y*T)| = g*D) :
    ∃ α : ℝ, F σ (U*α+S) (V*α+T) = 0 ∧ 4*y^2*|x/y-α| < 1 := by
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h] at hy
    exact short_basis hs hg hd large short hy hf
  · rw [abs_of_nonpos h] at hy
    have hn : F σ (-x*U+ -y*S) (-x*V+ -y*T) = -F σ (x*U+y*S) (x*V+y*T) := by
      unfold F
      ring
    have hf' := hn.symm ▸ (show |-F σ (x*U+y*S) (x*V+y*T)| = g*D by rwa [abs_neg])
    simpa only [neg_sq,neg_div_neg_eq] using short_basis hs hg hd large short hy hf'

/-- A sufficient numerical length inequality, without any choice of reduction algorithm. -/
theorem short_of_length (hd : 0 ≤ D) (hl : 3*(U^2+V^2)^2 ≤ 4*D^2) :
    4*(U^2+V^2) ≤ 5*D := by
  nlinarith only [hd,hl,sq_nonneg D,sq_nonneg U,sq_nonneg V]

end
end SFC3.ShortBasis
