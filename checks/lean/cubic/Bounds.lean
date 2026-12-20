import Model

/-! Conditional bounds for a reduced pair of columns. No lattice search. -/
namespace SFC3.Normal
noncomputable section

theorem standard_bounds (d x y : ℝ) :
    (standard d).eval x y ^ 2 ≤ 2*(x^2+y^2)^3 ∧
    (standard d).H x y ^ 2 ≤ (x^2+y^2)^2 := by
  have h : 0 ≤ (x^2-y^2)^2*(x^2+2*y^2) := by positivity
  rw [standard_eval]
  simp only [standard, Cubic.H, quad, Cubic.U, Cubic.V, Cubic.W, s]
  split
  · constructor
    · linarith only [h]
    · linarith only [show 0 ≤ x^2*y^2 by positivity]
  · constructor
    · linarith only [h, show 0 ≤ x^4*y^2 by positivity]
    · apply le_of_eq; ring

/-- Column order and the usual projection inequality of Gauss reduction. -/
def GaussReduced (Q : BasisMap ℝ) : Prop :=
  Q.p^2+Q.u^2 ≤ Q.q^2+Q.v^2 ∧
  4*(Q.p*Q.q + Q.u*Q.v)^2 ≤ (Q.p^2+Q.u^2)^2

theorem length_bound {Q : BasisMap ℝ} (h : GaussReduced Q) :
    3*(Q.p^2+Q.u^2)^2 ≤ 4*Q.det^2 := by
  have ha := area (1 : ℝ) 0 1 Q.p Q.u Q.q Q.v
  unfold polar quad at ha
  have hb := mul_le_mul_of_nonneg_left h.1 (show 0 ≤ Q.p^2+Q.u^2 by positivity)
  unfold BasisMap.det
  linarith only [ha,hb,h.2]

/-- Once reduced, the two coefficient bounds in §3 require no root-count split. -/
theorem coefficient_bounds {Q : BasisMap ℝ} {d : ℝ}
    (h : GaussReduced Q) (hd : |Q.det| = t d) :
    let G := (standard d).change Q
    27*G.A^4 ≤ 256*|d| ∧ 3*G.U^2 ≤ 4*|d| := by
  have h6 : Q.det^6 = |d| := by
    rw [← t_six d, ← hd, show 6 = 2*3 from rfl, pow_mul, pow_mul, sq_abs]
  have hl := length_bound h
  obtain ⟨ha,hu⟩ := standard_bounds d Q.p Q.u
  dsimp only
  rw [Cubic.U_change, ← h6]
  constructor
  · change 27*((standard d).eval Q.p Q.u)^4 ≤ _
    have h1 := pow_le_pow_left₀ (sq_nonneg _) ha 2
    have h2 := pow_le_pow_left₀ (by positivity) hl 3
    linarith only [h1,h2]
  · have h1 := mul_le_mul_of_nonneg_left hu (show 0 ≤ Q.det^4 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hl (show 0 ≤ Q.det^4 by positivity)
    linarith only [h1,h2]

end
end SFC3.Normal
