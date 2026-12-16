import DJetRow

/-! A single zero-weight argument for the two unmeasured cases.
When the orders of the two numerators coincide, the identity X/Y =
X²/(XY) regains the factor of two lost in adjoining square roots.
When they differ we can use the existing shallow-factor estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Fibre.D
open Jet Six

variable {K E : Type} [Field K] [Field E] {v : Val K} {A B C q n : ℕ}
  {x : K} {k t : ℝ}

theorem sq_diff (hv : Normal v q) (hq : q.Prime) (j : Lift v E) (hn : 0<n)
    (hs : x^2=(n:K)) (hp : Uniform.Admissible (n.factorization q) q) : Diff j x (-e₂ q) := by
  have hx := square_order hv hn hs
  by_cases h0 : m q n=0
  · have ht : Eqv v (n:K) 0 := (val_nat hv hn).shift h0
    have hh : Log j (x^2) 0 := by rw [hs];simpa using (diff_nat j n).1.log ht
    simpa [h0] using (hh.root hx.ne (v2n hv) le_rfl).diff hx.ge
  have hg := (age hp h0).1
  have hh : Log j (x^2) (-1) := by rw [hs];exact Gauss.Jets.nlog j hv hq n hn
  exact ((hh.root hx.ne (v2n hv) (by norm_num)).diff hx.ge).down (by linarith)

namespace Root
variable (r : D.Root K B C)

theorem diff (h : D.Input A B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E) :
    Diff j r.X (-e₂ q) ∧ Diff j r.Y (-e₂ q) := by
  have hb := sq_diff hv hq j h.hp.2.1 r.hb (h.bc q).1
  have hc := sq_diff hv hq j h.hp.2.2.1 r.hc (h.bc q).2
  have hg := (r.bval h hv).ge.down (div_nonneg (m_nonneg q B) (by norm_num : (0:ℝ)≤2))
  have hg' := (r.cval h hv).ge.down (div_nonneg (m_nonneg q C) (by norm_num : (0:ℝ)≤2))
  have he := neg_nonpos.mpr (e2bounds q).1
  exact ⟨hc.add hb hg' hg he,hc.sub hb hg' hg he⟩

theorem sum_diff (h : D.Input A B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E) :
    Diff j (r.X+r.Y) 0 := by
  have h₁ := sq_diff hv hq j h.hp.2.2.1 r.hc (h.bc q).2
  have h₂ := (r.cval h hv).ge.down (div_nonneg (m_nonneg q C) (by norm_num : (0:ℝ)≤2))
  rw [show r.X+r.Y=2*r.c by unfold X Y;ring]
  exact (diff_two j).prod h₁ (v2 hv).ge h₂ (e2bounds q).1 le_rfl le_rfl (by norm_num) (by linarith)

theorem log_equal (h : D.Input A B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E)
    (hx : Eqv v r.X (m q A/2)) (hy : Eqv v r.Y (m q A/2)) :
    Log j (r.U^3) (-(m q A)) := by
  have h₀ := m_nonneg q A
  have hp := r.val_prod h hv
  have hd : Diff j (r.X*r.Y) 0 := by
    rw [r.product h]
    exact (diff_nat j A).1.neg (diff_nat j A).2 le_rfl
  have h₁ : Log j (r.X*r.Y) (-(m q A)) := by simpa using hd.log hp
  have h₂ := (r.diff h hv hq j).1.log hx
  have h₃ := (h₂.pow hx.ne (v2n hv) (by linarith)).down (show -(m q A)≤_ by linarith)
  rw [r.cube_eq,show r.X/r.Y=r.X^2/(r.X*r.Y) by field_simp [hx.ne,hy.ne]]
  exact h₃.div h₁ (pow_ne_zero 2 hx.ne) hp.ne (by linarith)

variable [CharZero K]

theorem equal_chart (h : D.Input A B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E)
    (hb : m q B=0) (ha : q=3 → m q A=0)
    (hx : Eqv v r.X (m q A/2)) (hy : Eqv v r.Y (m q A/2)) :
    InChart j r.z (r.z^2) r.U (m q A+e₃ q/2) := by
  have hu : Eqv v r.U 0 := by simpa using r.Uval hx hy
  have h₀ := m_nonneg q A
  have hd := ((r.log_equal h hv hq j hx hy).root hu.ne (v3n hv) (by linarith)).diff hu.ge
  apply chart_of_diff (normal_at hv) (rational_law j hv hq) (eisen r.hz) hu.ge _ hd
  · change e₃ q/2≤_;linarith
  · change _≤e₃ q/2+_;linarith
  intro h3
  subst q
  have hoff : Eqv v (r.U^3-1) 0 := by
    change Eqv v (r.U^3-eps false) 0
    rw [r.offset false hy.ne]
    change Eqv v (2*r.b/r.Y) 0
    simpa [e₂,hb,ha rfl] using ((v2 hv).mul (r.bval h hv)).div hy
  by_contra hn
  obtain ⟨d,h₁,h₂⟩ := Eqv.of_ge ((val_one v).ge.sub hu.ge) hn
  have hq2 := (hu.pow 2).ge.down (show (0:ℝ)≤(2:ℕ)*((0:ℝ)) by norm_num)
  have hw := h₂.mul ((hq2.add hu.ge).add (val_one v).ge)
  rw [show (1-r.U)*(r.U^2+r.U+1)= -(r.U^3-1) by ring] at hw
  linarith only [h₁,hw.bound hoff.neg]

theorem deep (h : D.Input A B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E)
    (hc : m q C=0) (ha : 3≤m q A) : InChart j r.z (r.z^2) r.U (2*e₂ q/3+e₃ q/2) := by
  have hl : Log j (r.X*r.Y) (-1) := by
    rw [r.product h,←neg_one_mul]
    exact ((Gauss.Jets.log_neg1 j).down (by norm_num)).mul (Gauss.Jets.nlog j hv hq A h.hp.1)
      (neg_ne_zero.mpr one_ne_zero) (val_nat hv h.hp.1).ne (by norm_num)
  have hs := r.sum_diff h hv hq j
  rcases r.split h hv hc ha with ⟨hx,hy⟩|⟨hy,hx⟩
  · exact deep_chart hv hq j (eisen r.hz) hx hy ha hl hs r.cube_eq
  · rw [mul_comm] at hl
    rw [add_comm] at hs
    have hi : (r.U⁻¹)^3 = r.Y/r.X := by rw [inv_pow,r.cube_eq,inv_div]
    exact (deep_chart hv hq j (eisen r.hz).flip hy hx ha hl hs hi).reverse (r.Uval hx hy).ne

end Root
end FC.Fibre.D
#print axioms FC.Fibre.D.Root.equal_chart
#print axioms FC.Fibre.D.Root.deep
