import PositiveGainColumn
import TwelveIntegral

/-! Active flag tests directly from rational shifts of the joint
column, with the height correction kept outside the gain. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FC.Positive
open Gain Fibre Fibre.Test

def Valid (P : Profile) (p : ℝ) (dir : Direction) (c d w g : ℝ) :=
  0≤c ∧ d≤c ∧ 0≤w ∧
  ∃ s : Column P p, s.lower c d ∧ s.integrable w ∧
    (s.amount w-Test.cost dir*w)/(mass P:ℝ) ≤ g

variable {P : Profile} {p c d w g e δ S : ℝ} {dir : Direction}

theorem of_original (hs : Supported P) {s : Column P p} {C D : WithTop ℝ}
    (h : s.original C D) (hc : ↑c≤C) (hd : ↑d≤D)
    (hc0 : 0≤c) (hdc : d≤c) (hw : 0≤w) (hi : s.integrable w)
    (hf : S≤Test.cost dir) (hg : (s.amount w-S*w)/(mass P:ℝ)≤g) :
    Valid P p dir c d w g := by
  refine ⟨hc0,hdc,hw,s,h.lower hc hd,hi,le_trans ?_ hg⟩
  apply div_le_div_of_nonneg_right _ hs.mass_pos.le
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hf hw) _

theorem Valid.weaken {C D : ℝ} (h : Valid P p dir C D w g)
    (hc : c≤C) (hd : d≤D) (hc0 : 0≤c) (hdc : d≤c) :
    Valid P p dir c d w g := by
  obtain ⟨_,_,hw,s,h,hi,hg⟩ := h
  exact ⟨hc0,hdc,hw,s,h.weaken hc hd,hi,hg⟩

theorem paid (hp : 2≤p) (hs : Supported P) (v : Valid P p dir c d w g) (he : δ≤e) :
    Test.paidAt P dir c d w δ g e := by
  obtain ⟨hc,hd,hw,s,h,hi,hg⟩ := v
  refine ⟨hc,hd,hw,hs.mass_pos,he,?_⟩
  rw [div_le_iff₀ hs.mass_pos] at hg
  linarith only [hg,h.integral hs hp hw hi]

theorem charged (hp : 2≤p) (hs : Supported P) {a b : Row} {t : ℝ}
    (v : Valid P p dir (a.contact+t*b.contact) (a.deriv+t*b.deriv) (a.wt+t*b.wt) g)
    (he : δ≤e) : Test.charged P a b dir t δ g e := paid hp hs v he

theorem supported_f : Supported f := by constructor <;> norm_num [f,Sorted,Good,mass]
theorem supported_f2 : Supported Local6.f2 := by
  constructor <;> norm_num [Local6.f2,Sorted,Good,mass]
theorem supported_f3 : Supported f3 := by constructor <;> norm_num [f3,Sorted,Good,mass]
theorem supported_d4 : Supported d4 := by constructor <;> norm_num [d4,Sorted,Good,mass]
theorem supported_d5 : Supported d5 := by constructor <;> norm_num [d5,Sorted,Good,mass]
theorem supported_w : Supported Gain.w := by constructor <;> norm_num [Gain.w,Sorted,Good,mass]
theorem supported_plan (a : Local12.Plan) : Supported (Fibre.PQ.profile a) := by
  cases a
  · exact supported_f
  · exact supported_d4
  · exact supported_f
  · exact supported_w
  · exact supported_f

end FC.Positive
#print axioms FC.Positive.of_original
#print axioms FC.Positive.paid
#print axioms FC.Positive.charged
#print axioms FC.Positive.supported_plan
