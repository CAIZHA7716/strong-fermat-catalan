import ThirdOrder

/-! When v(W)=2, use Y=9/W−1. Its cubic equation costs one
power of 3. The perturbation W has order two, so the resulting
strict improvement closes the estimate even when Y is a unit. -/
set_option autoImplicit false
set_option maxHeartbeats 1530000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {W J y : K} {d : ℝ}

theorem from_y (s : Scale v 0 1) (hw : Eqv v W 2)
    (h₉ : Log j 9 (-1)) (hy : Log j (9/W-1) d) (hd : d≤ -1) :
    Log j W d := by
  have hf : Eqv v (9/W) 0 := (s.nine.div hw).shift (by norm_num)
  have h₀ : d≤0 := by linarith
  have h₁ := hf.ge.sub (val_one v).ge
  have h₂ := (hy.reg_ge h₁ le_rfl (show d≤0+d by simp)).add (reg_one j h₀) h₀
  rw [sub_add_cancel] at h₂
  have h₃ := (h₂.log hf).down (show d≤d-0 by simp)
  have h₄ := (h₉.down hd).div h₃ s.nine.ne hf.ne h₀
  rw [div_div_cancel₀ s.nine.ne] at h₄
  exact h₄

theorem deep_three_log (s : Scale v 0 1) (r : RationalLaw j)
    (hw : Eqv v W 2) (hf : Poles.fibre W J) (hj : J≠0) (hl : Log j J 0) :
    Log j W (-1) := by
  have h₉ : Log j 9 (-1) := by simpa only [Rat.cast_ofNat] using r 9 (by norm_num)
  have h₆₄ : Log j 64 0 := by
    have h : Reg j 64 0 := by simpa using reg_nat j 64 le_rfl
    exact (h.log s.c64).down (by norm_num)
  have he : (W-1)*(9/W-1)^3=64*J := by
    field_simp [hw.ne]
    unfold Poles.fibre at hf
    linear_combination hf
  have hd : Eqv v (W-1) 0 := (val_one v).sub_right hw.ge (by norm_num)
  have hy : (9/W-1)≠0 := by
    intro hz
    apply mul_ne_zero s.c64.ne hj
    rw [← he,hz];simp
  apply from_y s hw h₉ _ le_rfl
  apply Log.improve
  intro d h₀ h
  let t := min 0 (2+d)
  have ht : t≤0 := min_le_left _ _
  have ht' : t≤2+d := min_le_right _ _
  have h₁ := from_y s hw h₉ h h₀.le
  have h₂ := (h₁.reg hw (by norm_num) ht').sub (reg_one j ht) ht
  have h₃ := (h₂.log hd).down (show t≤t-0 by simp)
  have h₄ := (h₆₄.mul hl s.c64.ne hj le_rfl).down ht
  rw [← he] at h₄
  have h₅ := h₄.cancel h₃ hd.ne (pow_ne_zero 3 hy) ht
  have hn : Eqv v ((3:ℕ):K) 1 := by simpa using s.three
  exact ⟨t-1,lt_sub_iff_add_lt.mpr (lt_min (by linarith) (by linarith)),h₅.root hy hn ht⟩

end FC.Jet
#print axioms FC.Jet.deep_three_log
