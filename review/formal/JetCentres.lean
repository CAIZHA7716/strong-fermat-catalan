import DyadicUnit
import DyadicLowEnd

/-! Normalize near the branch T²=1. A single relation recovers the
full logarithmic estimate throughout the deep branches, including
different residue characteristics. -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
  {x k W J T : K} {a b c d m : ℝ}

theorem deep_log (s : Scale v a b) (hx : Eqv v x c) (hc : 0<c)
    (hk : k≠0) (hK : Log j k (-1)) (h8 : Log j 8 (-1))
    (e : x*(1-x)^3=k*(1+8*x)^3) : Log j x (-1) := by
  apply Log.improve
  intro d hd hl
  let t := min (-1) (c+d)
  have ht₁ : t≤-1 := min_le_left _ _
  have ht₂ : t≤c+d := min_le_right _ _
  have ht : t≤0 := by linarith
  have hh := (hx.ge.one_sub hc).ne
  have h₈ := s.eight.mul hx
  have ha := s.ha
  have h₈' : 0<3*a+c := by linarith
  have hW := ((h8.down hd.le).mul hl s.eight.ne hx.ne (by linarith)).one_add
    h₈ h₈' ht (by linarith)
  have hW' := ((val_one v).add_ge h₈.ge h₈').ne
  have hR : Log j ((1-x)^3*x) t := by
    rw [mul_comm,e];exact (hK.down ht₁).mul (hW.repeat_pow hW' ht 3) hk (pow_ne_zero 3 hW') ht
  have hL := hl.one_sub hx.ge hc ht ht₂
  exact ⟨t,lt_min hd (by linarith),hR.cancel (hL.repeat_pow hh ht 3) (pow_ne_zero 3 hh) hx.ne ht⟩

variable [CharZero K]

def centre (W : K) := (W-1)/8

theorem centre_equation (hf : Poles.fibre W J) :
    centre W*(1-centre W)^3=J/64*(1+8*centre W)^3 := by
  unfold centre
  unfold Poles.fibre at hf
  field_simp
  linear_combination 64*hf

theorem centre_val (s : Scale v a b) (hx : Eqv v (W-1) c) (hy : Eqv v (9-W) d) :
    Eqv v (centre W) (c-3*a) ∧ Eqv v (1-centre W) (d-3*a) := by
  refine ⟨hx.div s.eight,?_⟩
  rw [show 1-centre W=(9-W)/8 by unfold centre;ring]
  exact hy.div s.eight

theorem recover_gap (r : RationalLaw j) (h : Log j (centre W) (-1)) (hn : W-1≠0) :
    Log j (W-1) (-1) := by
  have h8 : Log j 8 (-1) := by simpa only [Rat.cast_ofNat] using r 8 (by norm_num)
  have h₁ := h.mul h8 (div_ne_zero hn (by norm_num)) (by norm_num) (by norm_num)
  unfold centre at h₁
  rwa [div_mul_cancel₀ _ (by norm_num : (8:K)≠0)] at h₁

theorem deep_gap (s : Scale v a b) (r : RationalLaw j)
    (hf : Poles.fibre W J) (hj : Eqv v J m) (hl : Log j J (-1))
    (hx : Eqv v (W-1) c) (hc : 3*a<c) : Log j (W-1) (-1) := by
  have h8 : Log j 8 (-1) := by simpa only [Rat.cast_ofNat] using r 8 (by norm_num)
  have h64 : Log j 64 (-1) := by simpa only [Rat.cast_ofNat] using r 64 (by norm_num)
  exact recover_gap r (deep_log s (hx.div s.eight) (by linarith)
    (hj.div s.c64).ne (hl.div h64 hj.ne s.c64.ne (by norm_num)) h8 (centre_equation hf)) hx.ne

theorem close_sign (s : Scale v a b) (r : RationalLaw j) (hc : 2*a<c)
    (hl : Log j (T^2-1) (-1)) (hx : Eqv v (T-1) (c-a)) :
    Log j (T-1) (-1) := by
  have h2 : Log j 2 (-1) := by simpa only [Rat.cast_ofNat] using r 2 (by norm_num)
  have h4 : Log j 4 (-1) := by simpa only [Rat.cast_ofNat] using r 4 (by norm_num)
  have hv := hx.div s.two
  have hu := (val_one v).add_ge hv.ge (by linarith)
  have h₁ : Log j ((T^2-1)/4) (-1) := by
    have hn : (T^2-1)/4≠0 := by
      rw [show (T^2-1)/4=(T-1)/2*(1+(T-1)/2) by ring]
      exact mul_ne_zero hv.ne hu.ne
    exact hl.div h4 (by intro e;apply hn;rw [e,zero_div]) s.four.ne (by norm_num)
  rw [show (T^2-1)/4=(T-1)/2*(1+(T-1)/2) by ring] at h₁
  have h₂ := (Log.small_add hv (by linarith) h₁).mul h2 hv.ne s.two.ne (by norm_num)
  rwa [div_mul_cancel₀ _ s.two.ne] at h₂

end FC.Jet
#print axioms FC.Jet.deep_gap
#print axioms FC.Jet.close_sign
