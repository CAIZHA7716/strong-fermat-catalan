import ATGLocalCp
import ATGLocalPeriod

/-! Convert the q-adic norm into an additive valuation normalized
by v(q)=1. The valuation at zero is +∞. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.ATG.Local.Cp
open Jet Real
variable {q : ℕ} [hq : Fact q.Prime]

def weight (q : ℕ) (r : ℝ) : WithTop ℝ :=
  if r=0 then ⊤ else ↑(-log r/log q)

theorem weight_le {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    weight q x ≤ weight q y ↔ y≤x := by
  by_cases hb : y=0
  · simp [hb,weight,hx]
  have hb' := lt_of_le_of_ne hy (Ne.symm hb)
  by_cases ha : x=0
  · simp [ha,weight,hb,hb'.not_ge]
  have ha' := lt_of_le_of_ne hx (Ne.symm ha)
  rw [weight,ite_eq_right ha,weight,ite_eq_right hb,WithTop.coe_le_coe,
    div_le_div_iff_of_pos_right (log_pos q_gt),neg_le_neg_iff,log_le_log_iff hb' ha']

omit hq in
theorem weight_mul (x y : ℝ) : weight q (x*y)=weight q x+weight q y := by
  by_cases ha : x=0
  · simp [weight,ha]
  by_cases hb : y=0
  · simp [weight,hb]
  rw [weight,ite_eq_right (mul_ne_zero ha hb),weight,ite_eq_right ha,weight,
    ite_eq_right hb,← WithTop.coe_add,WithTop.coe_eq_coe,log_mul ha hb]
  ring

def val (q : ℕ) [Fact q.Prime] : Val ℂ_[q] :=
  AddValuation.of (fun x => weight q ‖x‖)
    (by simp [weight]) (by simp [weight])
    (fun x y => by
      rcases le_total ‖x‖ ‖y‖ with h|h
      · exact (min_le_right _ _).trans
          ((weight_le (norm_nonneg y) (norm_nonneg _)).mpr
            ((PadicComplex.isNonarchimedean q x y).trans_eq (max_eq_right h)))
      exact (min_le_left _ _).trans
        ((weight_le (norm_nonneg x) (norm_nonneg _)).mpr
          ((PadicComplex.isNonarchimedean q x y).trans_eq (max_eq_left h))))
    (fun x y => by rw [norm_mul,weight_mul])

theorem val_apply (x : ℂ_[q]) : val q x=weight q ‖x‖ := rfl

theorem val_le {x y : ℂ_[q]} : val q x ≤ val q y ↔ ‖y‖≤‖x‖ :=
  weight_le (norm_nonneg x) (norm_nonneg y)

theorem ge_zero {x : ℂ_[q]} : Ge (val q) x 0 ↔ ‖x‖≤1 := by
  rw [Ge,show (↑(0:ℝ):WithTop ℝ)=val q 1 from (val q).map_one.symm,val_le,norm_one]

theorem val_q : Eqv (val q) (q:ℂ_[q]) 1 := by
  have hp := q_gt (q:=q)
  have h := log_pos hp
  rw [Eqv,val_apply,norm_q,weight,ite_eq_right (by positivity),WithTop.coe_eq_coe,
    one_div,log_inv,neg_neg,div_self h.ne']

end FC.Fibre.ATG.Local.Cp
#print axioms FC.Fibre.ATG.Local.Cp.val_le
#print axioms FC.Fibre.ATG.Local.Cp.val_q
