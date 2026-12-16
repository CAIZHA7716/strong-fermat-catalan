import PositiveGainUniform
import FeeBridgeFamily
import Jet

/-! Interface to the valuation and height comparisons. The coordinate
and its chosen derivative supply the two valuations. The only spectral
assumptions in Reading concern the rational-shift columns and the
actual gain after a single flag deduction. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FC.Positive
open Gain Fibre Fibre.Test
variable {K E : Type} [Field K] [Field E] {v : Jet.Val K} {j : Jet.Lift v E}

def Reading (j : Jet.Lift v E) (y : K) (P : Profile) (p : ℝ) (dir : Direction)
    (w g : ℝ) : Prop :=
  ∃ (s : Column P p) (S : ℝ), s.original (v y) (j.w (j.φ y * j.L y)) ∧ s.uniform ∧
    S ≤ Test.cost dir ∧ (s.amount w-S*w)/(mass P:ℝ) ≤ g

variable {P : Profile} {dir : Direction} {p c d w g e δ : ℝ} {y : K}

theorem Reading.valid (h : Reading j y P p dir w g)
    (hp : 2≤p) (hs : Supported P) (hc : Jet.Ge v y c) (hd : Jet.Diff j y d)
    (hc0 : 0≤c) (hdc : d≤c) (hw : 0≤w) : Valid P p dir c d w g := by
  obtain ⟨s,S,h,hu,hf,hg⟩ := h
  exact of_original hs h hc hd hc0 hdc hw (hu.integrable hs hp hw) hf hg

theorem Reading.paid (h : Reading j y P p dir w g)
    (hp : 2≤p) (hs : Supported P) (hc : Jet.Ge v y c) (hd : Jet.Diff j y d)
    (hc0 : 0≤c) (hdc : d≤c) (hw : 0≤w) (he : δ≤e) :
    Test.paidAt P dir c d w δ g e :=
  Positive.paid hp hs (h.valid hp hs hc hd hc0 hdc hw) he

theorem Reading.charged {a b : Row} {t : ℝ}
    (h : Reading j y P p dir (a.wt+t*b.wt) g) (hp : 2≤p) (hs : Supported P)
    (hc : Jet.Ge v y (a.contact+t*b.contact)) (hd : Jet.Diff j y (a.deriv+t*b.deriv))
    (hc0 : 0≤a.contact+t*b.contact) (hdc : a.deriv+t*b.deriv ≤ a.contact+t*b.contact)
    (hw : 0≤a.wt+t*b.wt) (he : δ≤e) : Test.charged P a b dir t δ g e :=
  h.paid hp hs hc hd hc0 hdc hw he

theorem perUnit_eq {q : ℕ} (hq : Nat.Prime q) {raw : ℕ → ℕ → ℝ} {i : ℕ}
    {s : Column P q} {S : ℝ} (h : raw q i = (s.amount w-S*w)*lg q) :
    FeeBridge.perUnit P raw q i = (s.amount w-S*w)/(mass P:ℝ) := by
  have hl : 0<lg q := Real.log_pos (by exact_mod_cast hq.one_lt)
  rw [FeeBridge.perUnit,h,mul_div_mul_right _ _ hl.ne']

theorem raw_reading {q : ℕ} (hq : Nat.Prime q) {raw : ℕ → ℕ → ℝ} {i : ℕ}
    {s : Column P q} {S : ℝ} (ho : s.original (v y) (j.w (j.φ y * j.L y)))
    (hu : s.uniform) (hf : S ≤ Test.cost dir)
    (h : raw q i = (s.amount w-S*w)*lg q) :
    Reading j y P q dir w (FeeBridge.perUnit P raw q i) :=
  ⟨s,S,ho,hu,hf,(perUnit_eq hq h).ge⟩

end FC.Positive
#print axioms FC.Positive.Reading.paid
#print axioms FC.Positive.Reading.charged
#print axioms FC.Positive.raw_reading
