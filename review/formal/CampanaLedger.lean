import Campana245Rates

/-! The six numerical comparisons for two minimal signatures and
their common consequences. A Resolved statement consists of explicit
inequalities. This file does not prove that geometry supplies them. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace FC.Campana
open Real Thirteen.Dual Seven

inductive Resolved (h s : ℝ) : Prop
  | tiny (h0 : h ≤ 100*log 2)
  | b7 (bound : 2*1.183*h-2451*log 2-1531*log 3-856*log 7-1018*s ≤
        2*(h+15*log 2)+8*(14*log 2+40*log 2)+overhead 480)
  | c7 (bound : 1.027*h-142*log 2-102*log 3-61*log 7-67*s ≤
        h+42*log 2+overhead 48)
  | d7 (t : ℝ) (bound : 1.231*t-log 2-25*log 2-23*log 3-20*log 7-13*s ≤
        t+3*log 2+overhead 6) (ht : h ≤ 24*t+42*log 2)
  | b5 (bound : 2*1.183*h-1848*log 2-1133*log 3-801*log 5-1018*s ≤
        2*h+320*log 2+overhead 360)
  | c5 (bound : 1.05*h-76*log 2-56*log 3-46*log 5-67*s ≤
        h+29*log 2+overhead 24)
  | d5 (t : ℝ) (bound : 1.105*t-log 2-24*log 2-21*log 3-19*log 5-13*s ≤
        t+3*log 2+overhead 6) (ht : h ≤ 24*t+29*log 2)

theorem Resolved.bound {h s : ℝ} (x : Resolved h s) (hs : 0≤s) :
    h < 32767*log 2+3072*s := by
  have hf : log 5≤3*log 2 :=
    (log_le_log (by norm_num : (0:ℝ)<5) (by norm_num : (5:ℝ)≤7)).trans seven
  cases x with
  | tiny h0 => linarith only [h0,hs,log_two_gt_d9]
  | b7 b | c7 b | b5 b | c5 b =>
    unfold overhead at b
    linarith only [b,hs,hf,seven,cost,log_two_gt_d9,log_three_lt_d9]
  | d7 t b ht | d5 t b ht =>
    unfold overhead at b
    linarith only [b,ht,hs,hf,seven,cost,log_two_gt_d9,log_three_lt_d9]

def cap (R : ℕ) := 2^32768*R^3072

theorem cap_large {R : ℕ} (hr : 0<R) : 8 < cap R := by
  have hk : (2:ℕ)^4≤2^32768 := Nat.pow_le_pow_right (by decide) (by decide)
  exact lt_of_lt_of_le (by decide : 8<(2:ℕ)^4)
    (hk.trans (Nat.le_mul_of_pos_right _ (pow_pos hr _)))

theorem Resolved.height {A B C R : ℕ} (x : Resolved (lg (max B C)) (lg R))
    (hp : Primitive A B C) (hr : 0<R) : mx A B C < cap R := by
  have hh := x.bound (log_nonneg (by exact_mod_cast (show 1≤R from hr)))
  have hb := half_log hp (u:=max B C) (by
    have := hp.2.2.2.2.2.2
    unfold mx;omega)
  have hcap : lg (cap R) = 32768*log 2+3072*lg R := by
    have hr' : (R:ℝ)≠0 := by positivity
    unfold cap lg
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
      log_pow,log_pow]
    push_cast;ring
  have hl : lg (mx A B C) < lg (cap R) := by
    unfold ht at hb
    linarith only [hcap,hh,hb]
  have hmx : (0:ℝ)<↑(mx A B C) := by exact_mod_cast mxpos hp
  have hc : (0:ℝ)<↑(cap R) := by exact_mod_cast (show 0<cap R from lt_trans (by decide) (cap_large hr))
  exact_mod_cast (log_lt_log_iff hmx hc).mp hl

end FC.Campana
#print axioms FC.Campana.Resolved.bound
#print axioms FC.Campana.Resolved.height
