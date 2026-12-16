import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Gain

/-! Exact isolated gains. Prove the antiderivatives with clipped
endpoints, without assuming either breakpoint lies inside a segment. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FC.Gain
open Real Set MeasureTheory intervalIntegral

def I₂ (c d w x : ℝ) := min (w*x) (min d (2*c-w*x))
def I₁ (c w x : ℝ) := min (w*x/2) (c-w*x/2)
def clipped (a b t : ℝ) := min b (max a t)

theorem pos_u {a b x : ℝ} (ha : 0<a) (hab : a≤b) (h : x∈uIcc a b) : 0<x := by
  rw [uIcc_of_le hab] at h
  exact ha.trans_le h.1

theorem weighted_int {a b : ℝ} {f : ℝ → ℝ} (ha : 0<a) (hab : a≤b)
    (hf : Continuous f) : IntervalIntegrable (fun x => f x/x^2) volume a b :=
  (hf.continuousOn.div (continuous_id.pow 2).continuousOn
    (fun _ hx => pow_ne_zero 2 (pos_u ha hab hx).ne')).intervalIntegrable

theorem int_affine {a b : ℝ} (ha : 0<a) (hab : a≤b) (r s : ℝ) :
    (∫ x in a..b, (r*x+s)/x^2) =
       r*(log b-log a)+s*(1/a-1/b) := by
  have hD : ∀ x ∈ uIcc a b, HasDerivAt (fun t => r*log t - s*t⁻¹) ((r*x+s)/x^2) x := by
    intro x hx
    have hn := (pos_u ha hab hx).ne'
    have h1 := (hasDerivAt_log hn).const_mul r
    have h2 := ((hasDerivAt_id' x).inv hn).const_mul s
    convert h1.sub h2 using 1
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hD (weighted_int (f:=fun t => r*t+s) ha hab (by fun_prop))]
  simp only [one_div]
  ring

theorem cont2 (c d w : ℝ) : Continuous (I₂ c d w) :=
  (continuous_const.mul continuous_id).min (continuous_const.min
    (continuous_const.sub (continuous_const.mul continuous_id)))

theorem clip_le {a b z : ℝ} (hab : a≤b) :
    a ≤ clipped a b z ∧ clipped a b z ≤ b :=
  ⟨le_min hab (le_max_left _ _),min_le_left _ _⟩

theorem left_clip {a b z x : ℝ} (ha : a<x) (hx : x<clipped a b z) : x<z := by
  unfold clipped at hx
  exact (lt_max_iff.mp (hx.trans_le (min_le_right _ _))).resolve_left (not_lt_of_ge ha.le)

theorem right_clip {a b z x : ℝ} (hx : clipped a b z<x) (hb : x<b) : z<x := by
  unfold clipped at hx
  have h := (min_lt_iff.mp hx).resolve_left (not_lt_of_ge hb.le)
  exact (le_max_right _ _).trans_lt h

theorem int_two {a b c d w : ℝ} (ha : 0<a) (hab : a≤b) (hd : d≤c) (hw : 0<w) :
    let l := clipped a b (d/w)
    let r := clipped a b ((2*c-d)/w)
    (∫ x in a..b, I₂ c d w x/x^2) =
      w*log (l*r/(a*b))+d*(1/l-1/r)+2*c*(1/r-1/b) := by
  intro l r
  have hal : a≤l := (clip_le hab).1
  have hrb : r≤b := (clip_le hab).2
  have hlr : l≤r := min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right
    (by linarith only [hd]) hw.le))
  have hl := ha.trans_le hal
  have hr := hl.trans_le hlr
  have hb := ha.trans_le hab
  have L : (∫ x in a..l, I₂ c d w x/x^2) = w*(log l-log a)+0*(1/a-1/l) := by
    rw [← int_affine ha hal]
    apply integral_congr_Ioo_of_le hal
    intro x hx
    have h := (lt_div_iff₀ hw).mp (left_clip hx.1 (show x<clipped a b (d/w) from hx.2))
    have h1 : w*x ≤ d := by nlinarith only [h]
    have h2 : w*x ≤ 2*c-w*x := by linarith only [h1,hd]
    simp [I₂,min_eq_left (le_min h1 h2)]
  have M : (∫ x in l..r, I₂ c d w x/x^2) = 0*(log r-log l)+d*(1/l-1/r) := by
    rw [← int_affine hl hlr]
    apply integral_congr_Ioo_of_le hlr
    intro x hx
    have h := (div_lt_iff₀ hw).mp (right_clip (show clipped a b (d/w)<x from hx.1)
      (hx.2.trans_le hrb))
    have j := (lt_div_iff₀ hw).mp (left_clip (hal.trans_lt hx.1)
      (show x<clipped a b ((2*c-d)/w) from hx.2))
    have h1 : d ≤ w*x := by nlinarith only [h]
    have h2 : d ≤ 2*c-w*x := by nlinarith only [j]
    simp [I₂,min_eq_left h2,min_eq_right h1]
  have R : (∫ x in r..b, I₂ c d w x/x^2) =
      -w*(log b-log r)+2*c*(1/r-1/b) := by
    rw [← int_affine hr hrb]
    apply integral_congr_Ioo_of_le hrb
    intro x hx
    have h := (div_lt_iff₀ hw).mp (right_clip
      (show clipped a b ((2*c-d)/w)<x from hx.1) hx.2)
    have h1 : 2*c-w*x ≤ d := by nlinarith only [h]
    have h2 : 2*c-w*x ≤ w*x := by linarith only [h1,hd]
    unfold I₂
    simp only [min_eq_right h1,min_eq_right h2]
    ring
  have hc := cont2 c d w
  rw [←integral_add_adjacent_intervals (weighted_int ha hal hc)
    (weighted_int hl (hlr.trans hrb) hc),
    ←integral_add_adjacent_intervals (weighted_int hl hlr hc) (weighted_int hr hrb hc),
    L,M,R,log_div (by positivity) (by positivity),log_mul hl.ne' hr.ne',log_mul ha.ne' hb.ne']
  ring

theorem int_one {a b c w : ℝ} (ha : 0<a) (hab : a≤b) (hw : 0<w) :
    let t := clipped a b (c/w)
    (∫ x in a..b, I₁ c w x/x^2) =
      w/2*log (t^2/(a*b))+c*(1/t-1/b) := by
  intro t
  have h : I₁ c w=I₂ (c/2) (c/2) (w/2) := by
    funext x
    simp only [I₁,I₂,show w/2*x=w*x/2 by ring,show 2*(c/2)=c by ring]
    rcases le_total (w*x/2) (c/2) with h|h
    · rw [min_eq_left (le_min h (by linarith)), min_eq_left (by linarith)]
    · rw [min_eq_right (show c-w*x/2≤c/2 by linarith)]
  rw [h,int_two ha hab le_rfl (show 0<w/2 by positivity)]
  have eq : 2*(c/2)-c/2=c/2 := by ring
  rw [eq,show c/2/(w/2) = c/w by field_simp,show 2*(c/2)=c by ring, pow_two]
  unfold t
  ring

end FC.Gain
#print axioms FC.Gain.int_one
#print axioms FC.Gain.int_two
