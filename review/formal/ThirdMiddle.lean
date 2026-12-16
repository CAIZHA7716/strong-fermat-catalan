import ThirdOrder

/-! The middle 3-adic case, v(T)=3/4. Divide the equation by 27
before differentiating. Both perturbations have order at least 1/4
and dlog(27) is integral. This gives the sharper bound −3/4
without adding a fourth root of 27 to the coefficient field. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] [CharZero K] {v : Val K} {j : Lift v E}
    {T : K} {h : ℝ}

theorem middle_identity (ht : T≠0) :
    T^4/27 = (1-2/3*T^2)+(8*eta T/27)*T^3 := by
  linear_combination (eta_identity ht)/27

theorem middle_log (s : Scale v 0 1) (r : RationalLaw j) (ht : Eqv v T (3/4))
    (he : Eqv v (eta T) h) (hh : 1≤h) (hl : Log j (eta T) (-1)) :
    Log j T (-(3/4)) := by
  have h₃ : Log j 3 (-1) := by simpa only [Rat.cast_ofNat] using r 3 (by norm_num)
  have h₂₇ : Log j 27 0 := by
    have hd := h₃.pow s.three.ne (show Eqv v ((3:ℕ):K) 1 by simpa using s.three) (by norm_num)
    simpa only [add_neg_cancel,show (3:K)^3=27 by norm_num] using hd
  have h₈ : Log j 8 (-1) := by simpa only [Rat.cast_ofNat] using r 8 (by norm_num)
  have hc := ((h₈.mul hl s.eight.ne he.ne (by norm_num)).div (h₂₇.down (by norm_num))
    (mul_ne_zero s.eight.ne he.ne) s.c27.ne (by norm_num))
  have hd : Log j (2/3) (-1) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using r (2/3) (by norm_num)
  have hv : Eqv v (T^4/27) 0 := ((ht.pow 4).div s.c27).shift (by norm_num)
  apply Log.improve
  intro d h₀ h
  let a := min (-1) d
  have h₁ : a≤ -1 := min_le_left _ _
  have h₂ : a≤d := min_le_right _ _
  have h₄ : a≤0 := by linarith
  let t := a+1/4
  have ht₀ : t≤0 := by unfold t;linarith
  have h₅ : d<t := by
    unfold t a;rw [← sub_lt_iff_lt_add];exact lt_min (by linarith) (by linarith)
  have hL : Reg j (2/3*T^2) t := (h.down h₂).polyPower ht hd (s.two.div s.three)
    2 h₄ h₁ (by norm_num) (by unfold t;norm_num;linarith)
  have hR : Reg j (8*eta T/27*T^3) t := (h.down h₂).polyPower ht hc
    ((s.eight.mul he).div s.c27) 3 h₄ h₁ (by norm_num;linarith) (by unfold t;norm_num;linarith)
  have hm := ((reg_one j ht₀).sub hL ht₀).add hR ht₀
  rw [← middle_identity ht.ne] at hm
  have hk := ((hm.log hv).down (show t≤t-0 by simp)).mul (h₂₇.down ht₀) hv.ne s.c27.ne ht₀
  rw [div_mul_cancel₀ _ s.c27.ne] at hk
  have hn : Eqv v ((4:ℕ):K) 0 := by rw [Nat.cast_ofNat];exact s.four.shift (by norm_num)
  exact ⟨t,h₅,by simpa only [sub_zero] using hk.root ht.ne hn ht₀⟩

end FC.Jet
#print axioms FC.Jet.middle_log
