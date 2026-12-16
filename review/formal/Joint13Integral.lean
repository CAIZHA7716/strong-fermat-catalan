import Joint13Base
import PositiveGainTripleIntegral

/-! Integrating four half-open bands. The two nonconstant dyadic
bands combine to one logarithm, which can be bounded directly. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Thirteen
open FC.Positive Real Set MeasureTheory

def affineBand13 (a b r s : ℝ) := r*(log b-log a)+s*(1/a-1/b)

theorem integral_four {f : ℝ → ℝ} {a b c p r s t v j k l m : ℝ}
    (hf : IntervalIntegrable (fun z => f z/z^2) volume 1 p)
    (ha : 1≤a) (hb : a≤b) (hc : b≤c) (hp : c≤p)
    (h₁ : ∀ z∈Ico 1 a, r*z+s≤f z)
    (h₂ : ∀ z∈Ico a b, t*z+v≤f z)
    (h₃ : ∀ z∈Ico b c, j*z+k≤f z)
    (h₄ : ∀ z∈Ico c p, l*z+m≤f z) :
    affineBand13 1 a r s + affineBand13 a b t v + affineBand13 b c j k + affineBand13 c p l m ≤
       ∫ z in (1:ℝ)..p, f z/z^2 := by
  have hi {x y : ℝ} (h₁ : 1≤x) (h₂ : x≤y) (h₃ : y≤p) :
      IntervalIntegrable (fun z => f z/z^2) volume x y := by
    apply hf.mono_set
    rw [uIcc_of_le h₂,uIcc_of_le (show 1≤p by linarith)]
    exact Icc_subset_Icc h₁ h₃
  have ia := hi le_rfl ha (by linarith)
  have ib := hi ha hb (by linarith)
  have ic := hi (ha.trans hb) hc hp
  have ip := hi ((ha.trans hb).trans hc) hp le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals ((ia.trans ib).trans ic) ip,
    ← intervalIntegral.integral_add_adjacent_intervals (ia.trans ib) ic,
    ← intervalIntegral.integral_add_adjacent_intervals ia ib]
  exact add_le_add (add_le_add (add_le_add
    (Dyadic.affine ia zero_lt_one ha (fun z x y => h₁ z ⟨x.le,y⟩))
    (Dyadic.affine ib (by linarith) hb (fun z x y => h₂ z ⟨x.le,y⟩)))
    (Dyadic.affine ic (by linarith) hc (fun z x y => h₃ z ⟨x.le,y⟩)))
    (Dyadic.affine ip (by linarith) hp (fun z x y => h₄ z ⟨x.le,y⟩))

def amountTwo (c d : ℝ) :=
    ((1-d)/2+(1+c)/4)*(1-4/5) + (1-d)/2*(4/5-15/22) +
    (1-3*d/2)*(15/22-30/53) + (1/2-d)*(30/53-1/2) + c/8*log (352/265)

def amountThree (d : ℝ) :=
    (1-d)/3*(1-45/53) + 1/6*(45/53-15/22) +
    (1/3-d)*(15/22-3/5) - d*(3/5-1/3)

theorem bands_two (c d : ℝ) :
    amountTwo c d=
      affineBand13 1 (5/4) 0 ((1-d)/2+(1+c)/4) +
      affineBand13 (5/4) (22/15) (c/8) ((1-d)/2) +
      affineBand13 (22/15) (53/30) 0 (1-3*d/2) +
      affineBand13 (53/30) 2 (c/8) (1/2-d) := by
  have he : log (352/265) = log (22/15)-log (5/4)+(log 2-log (53/30)) := by
    rw [← log_div (by norm_num : (22:ℝ)/15≠0) (by norm_num : (5:ℝ)/4≠0),
      ← log_div (by norm_num : (2:ℝ)≠0) (by norm_num : (53:ℝ)/30≠0),
      ← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [amountTwo,he]
  unfold affineBand13
  ring

theorem bands_three (d : ℝ) :
    amountThree d=
      affineBand13 1 (53/45) 0 ((1-d)/3) +
      affineBand13 (53/45) (22/15) 0 (1/6) +
      affineBand13 (22/15) (5/3) 0 (1/3-d) +
      affineBand13 (5/3) 3 0 (-d) := by
  unfold amountThree affineBand13
  ring

theorem log352 : 0.28390128 < log (352/265) := by
  have h := (Fees.log_approx (by norm_num : (0:ℝ)<352/265) 83 34).1
  norm_num at h
  linarith only [h,log_two_gt_d9]

theorem numeric_two0 :
    0.0081094 < (amountTwo (3/4) 1-Fibre.Test.cost .short*(3/16))/(Gain.mass u:ℝ) := by
  rw [mass_u,amountTwo,Fibre.Test.cost]
  linarith only [log352,log_two_lt_d9,log_three_gt_d9]

theorem numeric_two3 :
    0.1885203 < (amountTwo 1 (1/2)-Fibre.Test.cost .short*(1/4))/(Gain.mass u:ℝ) := by
  rw [mass_u,amountTwo,Fibre.Test.cost]
  linarith only [log352,log_two_lt_d9,log_three_gt_d9]

theorem numeric_three (d : ℝ) :
    -(0.24470+α*(d-1)) < amountThree d/(Gain.mass u:ℝ) := by
  rw [α,mass_u,amountThree]
  linarith only

end FC.Thirteen
#print axioms FC.Thirteen.integral_four
#print axioms FC.Thirteen.numeric_two0
#print axioms FC.Thirteen.numeric_two3
#print axioms FC.Thirteen.numeric_three
