import ATGMarkSixOdd

/-! Elementary bounds and limits for all complete blocks. The error used below is at most (1+log(6L))/L. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Finset Filter Topology

def η (n : ℕ) := H₀ n-log n
def error (L : ℕ) := (1+log (6*L:ℕ))/L

theorem H_eq (n : ℕ) : H₀ n = (harmonic n:ℝ) := by
  induction n with
  | zero => simp [H₀]
  | succ n ih =>
    rw [H₀,sum_Icc_succ_top (by omega),harmonic_succ]
    simp only [H₀] at ih
    rw [ih,one_div]
    push_cast
    rfl

theorem η_limit : Tendsto η atTop (𝓝 eulerMascheroniConstant) := by
  unfold η
  simpa only [←H_eq] using tendsto_harmonic_sub_log

theorem dilate {d : ℕ} (h : 0<d) :
    Tendsto (fun n : ℕ => d*n) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun n : ℕ => n) _ tendsto_id
  intro n
  exact Nat.le_mul_of_pos_left n h

theorem η_range {n : ℕ} (h : 0<n) :
    eulerMascheroniConstant ≤ η n ∧ η n≤eulerMascheroniConstant+1/n := by
  have h₁ := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have h₂ := eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hl := (log_step (x:=(n:ℝ)) (by positivity) (show (n:ℝ)≤n+1 by linarith)).2
  rw [add_sub_cancel_left] at hl
  rw [eulerMascheroniSeq',ite_eq_right h.ne'] at h₁
  rw [eulerMascheroniSeq] at h₂
  rw [η,H_eq]
  exact ⟨h₁.le,by linarith⟩

theorem H_range {n : ℕ} (h : 0<n) : 0≤H₀ n ∧ H₀ n≤1+log n := by
  have he := strictAnti_eulerMascheroniSeq'.antitone (show 1≤n from h)
  rw [eulerMascheroniSeq'_one,eulerMascheroniSeq',ite_eq_right h.ne',←H_eq] at he
  exact ⟨by unfold H₀; positivity,by linarith⟩

theorem log_six {L : ℕ} (hL : 0<L) :
    log (6*L:ℕ)=ell+log L := by
  rw [Nat.cast_mul,Nat.cast_ofNat,ell,log_mul (by positivity) (by positivity)]

theorem ρ_formula {L : ℕ} (hL : 0<L) : ρ (6*L)=ell+η (6*L)-η L := by
  rw [ρ_block,η,η,log_six hL]
  ring

theorem ρ_limit : Tendsto (fun L : ℕ => ρ (6*L)) atTop (𝓝 ell) := by
  have h := ((η_limit.comp (dilate (by decide : 0<6))).const_add ell).sub η_limit
  rw [add_sub_cancel_right] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact (ρ_formula hL).symm

theorem error_limit : Tendsto error atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => log n/(n:ℝ)) atTop (𝓝 0) := by
    have hh := tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa only [pow_one,one_mul,add_zero,Function.comp_def] using
      hh.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hc : Tendsto (fun n : ℕ => (1+ell)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := hc.add hl
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [error,log_six hL]
  ring

theorem ρ_product_bound {L : ℕ} (hL : 0<L) :
    |H₀ (6*L)*(ρ (6*L)-ell)|≤error L := by
  have h₁ := η_range hL
  have h₂ := η_range (show 0<6*L by omega)
  have h₃ : (1:ℝ)/(6*L:ℕ)≤1/L :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by exact_mod_cast show L≤6*L by omega)
  have h₄ := H_range (show 0<6*L by omega)
  rw [abs_mul,abs_of_nonneg h₄.1,ρ_formula hL,error,←mul_one_div]
  apply mul_le_mul h₄.2 _ (abs_nonneg _) (h₄.1.trans h₄.2)
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃]

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.η_limit
#print axioms FC.Fibre.ATG.H.Six.ρ_limit
#print axioms FC.Fibre.ATG.H.Six.error_limit
#print axioms FC.Fibre.ATG.H.Six.ρ_product_bound
