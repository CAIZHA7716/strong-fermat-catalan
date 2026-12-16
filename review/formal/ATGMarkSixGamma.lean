import ATGMarkSixPeriod

/-! Analytic contribution of an incomplete block. The Bohr–Mollerup inequalities give an explicit uniform error without a quantitative form of Stirling's theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Finset BohrMollerup

def shift (r : ℕ) :=
  if r=0 then 0 else ((r:ℝ)-6)*ell+6*log (Gamma (r/6))
def tail (k : ℕ) := D k-D (6*(k/6))-shift (k%6)

theorem log_step {x y : ℝ} (hx : 0<x) (h : x≤y) :
    0≤log y-log x ∧ log y-log x ≤ (y-x)/x := by
  have hy := hx.trans_le h
  refine ⟨sub_nonneg.mpr (log_le_log hx h),?_⟩
  rw [←log_div hy.ne' hx.ne',sub_div,div_self hx.ne']
  exact log_le_sub_one_of_pos (div_pos hy hx)

theorem gamma_bounds {x : ℝ} {q : ℕ} (hx : 0<x) (hx' : x≤1) (hq : 0<q) :
    0≤log (Gamma x)-logGammaSeq x q ∧ log (Gamma x)-logGammaSeq x q≤1/q := by
  have he {y : ℝ} (hy : 0<y) :
      (log ∘ Gamma) (y+1)=(log ∘ Gamma) y+log y := by
    rw [Function.comp_apply,Gamma_add_one hy.ne',log_mul hy.ne' (Gamma_pos_of_pos hy).ne',
      Function.comp_apply,add_comm]
  have hl := le_logGammaSeq convexOn_log_Gamma (fun {_} => he) hx hx' q
  have hg := ge_logGammaSeq convexOn_log_Gamma (fun {_} => he) hx hq.ne'
  simp only [Function.comp_apply,Gamma_one,log_one,zero_add] at hl hg
  have hh := log_step (x:=(q:ℝ)) (by positivity) (show (q:ℝ)≤q+1 by linarith)
  rw [add_sub_cancel_left] at hh
  have hu := mul_le_mul_of_nonneg_right hx' hh.1
  constructor <;> linarith only [hl,hg,hh.2,hu]

theorem res_sum {r : ℕ} (hr : 0<r) (hr' : r<6) (q : ℕ) :
    (∑ i∈Icc 1 (6*q+r),if 6∣6*q+r-i then log i else 0) =
      ((q:ℝ)+1)*ell + ∑ i∈range (q+1),log (r/6+i:ℝ) := by
  rw [←sum_filter]
  calc
    _ = ∑ i∈range (q+1),log (6*i+r:ℕ) := by
      symm
      apply sum_nbij' (fun i => 6*i+r) (fun i => i/6)
      all_goals
        intro i hi
        simp only [mem_Icc,mem_filter,mem_range] at hi ⊢
      all_goals omega
    _ = _ := by
      have h (i : ℕ) : log (6*i+r:ℕ)=ell+log (r/6+i:ℝ) := by
        push_cast
        rw [ell,←log_mul (by positivity) (by positivity)]
        congr 1; ring
      simp only [h,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]

theorem D_res {r : ℕ} (hr : 0<r) (hr' : r<6) (q : ℕ) :
    D (6*q+r)=lf (6*q+r) -
      6*(((q:ℝ)+1)*ell + ∑ i∈range (q+1),log (r/6+i:ℝ)) := by
  rw [D,part,←res_sum hr hr',←log_part,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only [δ]
  split <;> ring

theorem tail_res {r q : ℕ} (hr : 0<r) (hr' : r<6) (hq : 0<q) :
    tail (6*q+r)=lf (6*q+r)-lf (6*q)-r*log (6*q:ℕ)
      - 6*(log (Gamma (r/6))-logGammaSeq (r/6) q) := by
  rw [tail,show (6*q+r)/6=q by omega,show (6*q+r)%6=r by omega,D_res hr hr',D_block,
    b_block,shift,ite_eq_right hr.ne',logGammaSeq,Nat.cast_mul,Nat.cast_ofNat,
    log_mul (by positivity) (by positivity),←show ell=log 6 from rfl]
  unfold lf
  ring

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.gamma_bounds
#print axioms FC.Fibre.ATG.H.Six.tail_res
