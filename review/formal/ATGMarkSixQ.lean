import ATGMarkSixHarmonic

/-! The difference of the two logarithmic harmonic sums needs no Stieltjes constant. Compare neighbouring cells and telescope a reciprocal error. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Finset Filter Topology

def errQ (n : ℕ) := logPart n - (log n)^2/2

theorem log_increment {x : ℝ} (hx : 0<x) :
    1/(x+1)≤log (x+1)-log x ∧ log (x+1)-log x≤1/x := by
  have h₁ := log_le_sub_one_of_pos (div_pos hx (show 0<x+1 by positivity))
  rw [log_div hx.ne' (by positivity),show x/(x+1)-1 = -(1/(x+1)) by field_simp;ring] at h₁
  have h₂ := (log_step hx (show x≤x+1 by linarith)).2
  rw [add_sub_cancel_left] at h₂
  exact ⟨by linarith,h₂⟩

theorem compare_step {x M : ℝ} (hx : 1≤x) (hM : log (x+1)≤M) :
    |log (x+1)/(x+1) - ((log (x+1))^2-(log x)^2)/2| ≤
       (1+M)*(1/x-1/(x+1)) := by
  have hp : 0<x := lt_of_lt_of_le zero_lt_one hx
  have hl := log_increment hp
  have h₁ : 0≤log (x+1) := log_nonneg (by linarith)
  have h₂ : 0≤1/(x+1) := by positivity
  have h₃ : 0≤1/x-1/(x+1) := sub_nonneg.mpr (hl.1.trans hl.2)
  have h₄ := mul_le_mul_of_nonneg_left hl.1 h₁
  have h₅ := mul_le_mul_of_nonneg_left hl.2 h₁
  have h₆ := mul_le_mul_of_nonneg_right hM h₃
  have h₇ := mul_nonneg (h₁.trans hM) h₃
  have h₈ : (log (x+1)-log x)^2≤(1/x)^2 := by
    exact pow_le_pow_left₀ (h₂.trans hl.1) hl.2 _
  have h₉ : (1/x)^2≤2*(1/x-1/(x+1)) := by
    field_simp
    linarith
  rw [abs_le]
  simp only [div_eq_mul_inv] at h₃ h₄ h₅ h₆ h₇ h₈ h₉ ⊢
  constructor <;> nlinarith only [h₃,h₄,h₅,h₆,h₇,h₈,h₉,sq_nonneg (log (x+1)-log x)]

theorem errQ_bound {L n T : ℕ} (hL : 0<L) (hl : L≤n) (hn : n≤T) :
    |errQ n-errQ L|≤(1+log T)*(1/L-1/(n:ℝ)) := by
  induction n, hl using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have he := compare_step (x:=(n:ℝ)) (by exact_mod_cast hL.trans_le h)
      (M:=log T) (log_le_log (by positivity) (by exact_mod_cast hn))
    have hu : errQ (n+1)-errQ n=
        log ((n:ℝ)+1)/(n+1) - ((log ((n:ℝ)+1))^2-(log n)^2)/2 := by
      rw [errQ,errQ,logPart,logPart,sum_Icc_succ_top (by omega),Nat.cast_succ]
      ring
    rw [←hu] at he
    specialize ih (by omega)
    rw [←sub_add_sub_cancel (errQ (n+1)) (errQ n) (errQ L)]
    refine (abs_add_le _ _).trans ((add_le_add he ih).trans_eq ?_)
    rw [Nat.cast_succ]
    ring

theorem errQ_block {L : ℕ} (hL : 0<L) : |errQ (6*L)-errQ L| ≤ error L := by
  have he := errQ_bound hL (show L≤6*L by omega) le_rfl
  refine he.trans ?_
  rw [error,←mul_one_div (1+log (6*L:ℕ))]
  have h₀ := log_nonneg (show (1:ℝ)≤(6*L:ℕ) by exact_mod_cast show 1≤6*L by omega)
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (show 0≤(1:ℝ)/(6*L:ℕ) by positivity)) (by positivity)

theorem Q_formula {L : ℕ} (hL : 0<L) :
    Q (6*L)=ell^2/2-ell*η L+(errQ (6*L)-errQ L) := by
  rw [Q_block,errQ,errQ,η,log_six hL]
  ring

theorem error_zero {f : ℕ → ℝ} (h : ∀ L : ℕ, 0<L → |f L|≤error L) :
    Tendsto f atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (by
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [Real.norm_eq_abs]
    exact h L hL) error_limit

theorem Q_limit :
    Tendsto (fun L : ℕ => Q (6*L)) atTop (𝓝 (ell^2/2-ell*eulerMascheroniConstant)) := by
  have hh := error_zero (f:=fun L => errQ (6*L)-errQ L) (fun _ h => errQ_block h)
  have h := ((η_limit.const_mul ell).const_sub (ell^2/2)).add hh
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact (Q_formula hL).symm

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.Q_limit
