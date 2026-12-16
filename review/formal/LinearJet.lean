import JetPoly

/-! Integral expressions can be differentiated modulo integral error.
The right hand side of Lin may have negative valuation. In particular,
two such formulas for one element give a congruence, without requiring
the chosen logarithmic coefficients to be a derivation. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {x y : K} {a b : E}

def Lin (j : Lift v E) (x : K) (a : E) :=
  Ge v x 0 ∧ Ge j.w (j.φ x*j.L x-a) 0

theorem Reg.lin (h : Reg j x 0) : Lin j x 0 :=
  ⟨h.1, by rw [sub_zero]; exact h.2⟩

theorem Lin.sub (h : Lin j x a) (k : Lin j y b) : Lin j (x-y) (a-b) := by
  refine ⟨h.1.sub k.1,?_⟩
  convert (j.diffSub x y h.1 k.1).add (h.2.sub k.2) using 1
  ring

theorem Lin.neg (h : Lin j x a) : Lin j (-x) (-a) := by
  have hz : Lin j 0 0 := Reg.lin ⟨Ge.zero _ _,Diff.zero _ _⟩
  simpa only [zero_sub] using hz.sub h

theorem Lin.add (h : Lin j x a) (k : Lin j y b) : Lin j (x+y) (a+b) := by
  simpa only [sub_neg_eq_add] using h.sub k.neg

theorem Lin.same (h : Lin j x a) (k : Lin j y b) (e : x=y) : Ge j.w (a-b) 0 := by
  subst y
  convert k.2.sub h.2 using 1
  ring

theorem Lin.mono (j : Lift v E) (hx : Ge v x 0) (hn : x≠0) (n : ℕ) :
    Lin j (x^n) ((j.φ x)^n*n*j.L x) := by
  have hv : Ge v (x^n) 0 := (hx.pow n).down (by simp)
  refine ⟨hv,?_⟩
  have he := ((hv.map j).mul (power_error j hn n)).down (show (0:ℝ)≤0+0 by simp)
  convert he using 1
  rw [map_pow];ring

theorem Lin.scale (h : Reg j x 0) (k : Lin j y b) : Lin j (x*y) (j.φ x*b) := by
  refine ⟨(h.1.mul k.1).down (by simp),?_⟩
  by_cases hx : x=0
  · simpa only [hx,zero_mul,map_zero,sub_zero] using (Ge.zero j.w 0)
  by_cases hy : y=0
  · subst y
    have h₁ := ((h.1.map j).mul k.2).down (show (0:ℝ)≤0+0 by simp)
    simpa only [mul_zero,map_zero,zero_mul,mul_sub] using h₁
  have h₁ := ((h.1.map j).mul k.2).down (show (0:ℝ)≤0+0 by simp)
  have h₂ := ((k.1.map j).mul h.2).down (show (0:ℝ)≤0+0 by simp)
  have h₃ := (((h.1.map j).mul (k.1.map j)).mul (j.logMul x y hx hy)).down
    (show (0:ℝ)≤0+0+0 by simp)
  convert (h₁.add h₂).add h₃ using 1
  rw [map_mul];ring

end FC.Jet
#print axioms FC.Jet.Lin.scale
#print axioms FC.Jet.Lin.mono
