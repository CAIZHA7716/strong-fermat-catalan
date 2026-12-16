import PositiveGainTripleIntegral

/-! Short dyadic flag at order three. All slots share a bracket and
a column. The only input beyond ordinary positive readings is the
kernel equation at each active upper frequency. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FC.Positive
open Gain Jet Real

variable {K E : Type} [Field K] [Field E] {ν : Val K} {J : Lift ν E} {y : K} {g : ℝ}

theorem TripleReading.exact_gain (h : TripleReading J y g)
    (hc : Ge ν y (5/2)) (hd : Diff J y (1/2)) :
    (4/5+(3/8)*log (10/9)-Fibre.Test.cost .short*(3/4))/(mass d5:ℝ) ≤ g := by
  obtain ⟨s,S,ho,hu,ht,hf,hg⟩ := h
  obtain ⟨δ,he,hδ⟩ := fixed_exists hd (5/2)
  have hy := hc.map J
  have hi : IntervalIntegrable (fun u => s.value (3/4) u/u^2) MeasureTheory.volume 1 2 :=
    hu.integrable supported_d5 (by norm_num) (by norm_num)
  have hm := Dyadic.bands hi
    (fun _ => Dyadic.three_slots ht ho hy he hδ)
    (fun _ => Dyadic.two_slots ht ho hy he hδ)
  change 4/5+(3/8)*log (10/9) ≤ s.amount (3/4) at hm
  exact (div_le_div_of_nonneg_right (sub_le_sub hm
    (mul_le_mul_of_nonneg_right hf (by norm_num))) supported_d5.mass_pos.le).trans hg

theorem TripleReading.short_raw (h : TripleReading J y g)
    (hc : Ge ν y (5/2)) (hd : Diff J y (1/2)) : 0.60428 ≤ g :=
  Dyadic.numeric le_rfl le_rfl (h.exact_gain hc hd)

theorem TripleReading.short (h : TripleReading J y g)
    (hc : Ge ν y (5/2)) (hd : Diff J y (1/2)) : 0.57863 ≤ g :=
  le_trans (by norm_num) (h.short_raw hc hd)

end FC.Positive
#print axioms FC.Positive.TripleReading.exact_gain
#print axioms FC.Positive.TripleReading.short_raw
#print axioms FC.Positive.TripleReading.short
