import PoleJet

/-! Linear and polynomial estimates, always keeping the error term
integral. A positive bound is used only when recovered from a log
coefficient or by an exact algebraic identity. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {x y z : K} {a b c d t : ℝ}

theorem Ge.neg (h : Ge v x a) : Ge v (-x) a := by
  unfold Ge; rw [v.map_neg]; exact h

theorem Eqv.neg (h : Eqv v x a) : Eqv v (-x) a := by
  unfold Eqv; rw [v.map_neg]; exact h

theorem Ge.zero (v : Val K) (a : ℝ) : Ge v 0 a := by unfold Ge;rw [v.map_zero];exact le_top

theorem Ge.pow (h : Ge v x a) (n : ℕ) : Ge v (x^n) (n*a) := by
  unfold Ge
  rw [v.map_pow,← nsmul_eq_mul,WithTop.coe_nsmul]
  exact nsmul_le_nsmul_right h n

theorem Eqv.of_ge (h : Ge v x a) (k : ¬Eqv v x a) : ∃ d, a<d ∧ Ge v x d := by
  by_cases hx : x=0
  · subst x;exact ⟨a+1,by linarith,Ge.zero v _⟩
  obtain ⟨d,hd⟩ := finite v hx
  exact ⟨d,WithTop.coe_lt_coe.mp (lt_of_le_of_ne h (Ne.symm k) |>.trans_eq hd),hd.ge⟩

theorem Eqv.sub_ge (h : Eqv v x a) (k : Ge v y b) (hab : a<b) : Eqv v (x-y) a := by
  have hl : v x<v y := Eq.trans_lt h ((WithTop.coe_lt_coe.mpr hab).trans_le k)
  exact Eq.trans (v.map_sub_eq_of_lt_left hl) h

theorem Eqv.add_ge (h : Eqv v x a) (k : Ge v y b) (hab : a<b) : Eqv v (x+y) a := by
  simpa only [sub_neg_eq_add] using h.sub_ge k.neg hab

theorem Eqv.sub_right (h : Eqv v x a) (k : Ge v y b) (hab : a<b) : Eqv v (y-x) a := by
  simpa only [neg_sub] using (h.sub_ge k hab).neg

theorem Diff.zero (j : Lift v E) (a : ℝ) : Diff j 0 a := by
  unfold Diff;rw [map_zero,zero_mul];exact Ge.zero j.w _

theorem Diff.neg (h : Diff j x a) (hx : Ge v x 0) (ha : a≤0) : Diff j (-x) a := by
  simpa only [zero_sub] using (Diff.zero j a).sub h (Ge.zero v _) hx ha

theorem Diff.add (h : Diff j x a) (k : Diff j y a) (hx : Ge v x 0) (hy : Ge v y 0)
    (ha : a≤0) : Diff j (x+y) a := by
  simpa only [sub_neg_eq_add] using h.sub (k.neg hy ha) hx hy.neg ha

theorem Diff.prod (h : Diff j x a) (k : Diff j y b) (hx : Ge v x c) (hy : Ge v y d)
    (hc : 0≤c) (hd : 0≤d) (ht : t≤0) (ha : t≤a+d) (hb : t≤c+b) :
    Diff j (x*y) t := by
  by_cases hx' : x=0
  · rw [hx',zero_mul];exact Diff.zero _ _
  by_cases hy' : y=0
  · rw [hy',mul_zero];exact Diff.zero _ _
  have he := ((hx.map j).mul (hy.map j)).mul (j.logMul _ _ hx' hy')
  have he' := he.down (show 0≤c+d+0 by linarith)
  rw [show j.φ x*j.φ y*(j.L (x*y)-(j.L x+j.L y))=
    j.φ (x*y)*j.L (x*y) - (j.φ x*j.L x*j.φ y+j.φ x*(j.φ y*j.L y)) by rw [map_mul];ring] at he'
  exact (((Ge.mul h (hy.map j)).down ha).add (((hx.map j).mul k).down hb)).transfer he' ht

theorem Diff.mul (h : Diff j x a) (k : Diff j y a) (hx : Ge v x 0) (hy : Ge v y 0)
    (ha : a≤0) : Diff j (x*y) a :=
  h.prod k hx hy le_rfl le_rfl ha (by linarith) (by linarith)

theorem Diff.unitInv (h : Diff j x a) (hx : Eqv v x 0) (ha : a≤0) :
    Diff j x⁻¹ a := by
  have k := (h.log hx).inv hx.ne (by linarith)
  simpa only [neg_zero,sub_zero,zero_add] using k.diff hx.inv.ge

theorem Diff.unitDiv (h : Diff j x a) (k : Diff j y a) (hx : Ge v x 0)
    (hy : Eqv v y 0) (ha : a≤0) : Diff j (x/y) a := by
  rw [div_eq_mul_inv]
  exact h.mul (k.unitInv hy ha) hx (hy.inv.ge.down (by norm_num)) ha

theorem Diff.pow (h : Diff j x a) (hx : Ge v x 0) (ha : a≤0) (n : ℕ) :
    Diff j (x^n) a := by
  induction n with
  | zero => rw [pow_zero];exact (diff_one j).down ha
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul h ((hx.pow n).down (by simp)) hx ha

theorem diff_nat (j : Lift v E) (n : ℕ) : Diff j (n:K) 0 ∧ Ge v (n:K) 0 := by
  induction n with
  | zero => rw [Nat.cast_zero];exact ⟨Diff.zero _ _,Ge.zero _ _⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ⟨ih.1.add (diff_one j) ih.2 (val_one v).ge le_rfl,ih.2.add (val_one v).ge⟩

theorem diff_two (j : Lift v E) : Diff j 2 0 := by simpa using (diff_nat j 2).1

theorem Eqv.root {n : ℕ} (h : Eqv v (x^n) a) (hn : 0<n) : Eqv v x (a/n) := by
  obtain ⟨r,hr⟩ := finite v (show x≠0 from fun hz => h.ne (by rw [hz,zero_pow hn.ne']))
  have hh := (hr.pow n).unique h
  rw [← hh,mul_div_cancel_left₀ _ (by positivity : (n:ℝ)≠0)]
  exact hr

end FC.Jet
#print axioms FC.Jet.Diff.prod
#print axioms FC.Jet.diff_nat
