import ArchSix
import Mathlib.Tactic.LinearCombination

/-! Sharp enough archimedean bound for the X cover. In the opposite-sign
case its two cubics combine into a single one for half the product.
No subdivision of the archimedean parameter is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
noncomputable section
namespace FC.Fibre.X
open Real

def Root (q x z : ℝ) : Prop :=
  0<z ∧ ∃ t : ℝ, t^3=x ∧ z^3=3*t*z+q

theorem plus {r z : ℝ} (hr : 0≤r) (hz : Root (2*(1+r)) ((1+r)^2) z) :
    (z/2)^3=1+r := by
  obtain ⟨hz,t,ht,e⟩ := hz
  have h : (z^3-8*(1+r))*(z^3+(1+r))^2=0 := by
    have he := congrArg (fun y : ℝ => y^3)
      (show z^3-2*(1+r)=3*t*z by linarith only [e])
    linear_combination he + 27*z^3*ht
  have h' := (mul_eq_zero.mp h).resolve_right (by positivity)
  linarith only [h']

theorem prod_cubic {r z w : ℝ} (hr : 0≤r)
    (hz : Root (2*(1+r)) ((1+r)^2) z) (hw : Root (2*(1+r)) ((1-r)^2) w) :
    ∃ u : ℝ, u^3=(1-r^2)^2 ∧ (z*w/2)^3=3*u*(z*w/2)+2*(1+r)^2 := by
  have h := plus hr hz
  obtain ⟨_,t,ht,e⟩ := hw
  refine ⟨(z/2)^2*t,?_,?_⟩
  · rw [mul_pow,ht,show ((z/2)^2)^3=((z/2)^3)^2 by ring,h]
    ring
  · linear_combination (z/2)^3*e+2*(1+r)*h

theorem tangent {r u : ℝ} (hr : 0≤r) (hr' : r≤1) (hu : u^3=(1-r^2)^2) :
    u ≤ 1-2*r^2/3 := by
  have a : 0≤9-8*r^2 := by nlinarith
  have b := mul_nonneg (show 0≤r^4/27 by positivity) a
  apply (show Odd 3 by decide).strictMono_pow.le_iff_le.mp
  linarith only [hu,b]

theorem half_prod {r u y : ℝ} (hr : 0≤r) (hr' : r≤1) (hu : u^3=(1-r^2)^2)
    (hy : 0<y) (he : y^3=3*u*y+2*(1+r)^2) : y≤87/40 := by
  have h := tangent hr hr' hu
  have hb := mul_le_mul_of_nonneg_right h hy.le
  by_contra! hl
  have h1 : 0< y^2+(87/40)*y+(87/40)^2-3+2*r^2 := by nlinarith [sq_nonneg r]
  have h2 := mul_pos (sub_pos.mpr hl) h1
  linarith only [h2,he,hb,sq_nonneg (47*r-40)]

theorem opposite {r z w : ℝ} (hr : 0≤r) (hr' : r≤1)
    (hz : Root (2*(1+r)) ((1+r)^2) z) (hw : Root (2*(1+r)) ((1-r)^2) w) :
    z*w ≤ (2087/1000)^2 := by
  obtain ⟨u,hu,e⟩ := prod_cubic hr hz hw
  have hp := div_pos (mul_pos hz.1 hw.1) (by norm_num : (0:ℝ)<2)
  linarith only [half_prod hr hr' hu hp e]

theorem single {q z : ℝ} (hq : q ≤ 2.829) (hz : Root q 1 z) : z ≤ 2087/1000 := by
  obtain ⟨hz,t,ht,e⟩ := hz
  have ht' : t=1 := (show Odd 3 by decide).pow_inj.mp (by rw [ht,one_pow])
  rw [ht'] at e
  by_contra! h
  have ha : 0< z^2+(2087/1000)*z+(2087/1000)^2-3 := by nlinarith
  have hh := mul_pos (sub_pos.mpr h) ha
  linarith only [hh,e,hq]

theorem same_sign {b c z w : ℝ} (hb : 0≤b) (hc : 0≤c) (hs : b+c=1)
    (hz : Root (2*(√b+√c)) 1 z) (hw : Root (2*(√b+√c)) 1 w) :
    z*w ≤ (2087/1000)^2 := by
  have hq : 2*(√b+√c)≤2.829 := by
    nlinarith only [Real.sq_sqrt hb,Real.sq_sqrt hc,hs,sq_nonneg (√b-√c),
      sq_nonneg (√b+√c-2.829/2)]
  rw [pow_two]
  exact mul_le_mul (single hq hz) (single hq hw) hw.1.le (by norm_num)

theorem log_product {z w : ℝ} (hz : 0<z) (hw : 0<w) (h : z*w≤(2087/1000)^2) :
    (log z+log w)/4 < 0.368 := by
  have h1 := log_frac_lt (a:=2087) (b:=1000) (n:=65) (k:=69)
    (by decide) (by decide) (by decide +kernel)
  have h2 := log_le_log (mul_pos hz hw) h
  rw [log_pow,log_mul hz.ne' hw.ne'] at h2
  norm_num only [Nat.cast_ofNat] at h1 h2
  linarith only [h1,h2,log_two_lt_d9]

end FC.Fibre.X
#print axioms FC.Fibre.X.half_prod
#print axioms FC.Fibre.X.opposite
#print axioms FC.Fibre.X.same_sign
