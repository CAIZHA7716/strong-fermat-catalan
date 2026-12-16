import OcticJetTests

/-! From an octic system with raw single-mark comparisons and
pointwise column readings to the public source for x²+z⁴=yⁿ. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Octic
open Jet Gain Mark

variable {K : Type} [Field K] [CharZero K] {x z B q y n : ℕ}
  {U : ℂ} {hz : 0<z}

def System.localData (s : System K B z hz U) : Prop :=
  ∀ i, ∀ q∈s.p.S, ∀ t∈s.p.above q,
    (s.r.mark hz i).Sample (s.v q t) q (s.gain i q t)

theorem seven (hn : 7≤n) (hb : m q (y^n)≠0) : 7≤m q (y^n) := by
  rw [m_pow] at hb ⊢
  have h1 := m_ge (right_ne_zero_of_mul hb)
  have h2 : (7:ℝ)≤n := by exact_mod_cast hn
  exact h2.trans (le_mul_of_one_le_right (by positivity) h1)

theorem provideTests (h : Input x z (y^n)) (hn : 7≤n) (hf : Fiber8 U (y^n) (z^4))
    (s : System K (y^n) z h.hz U) (hs : s.localData) :
    Test.Admits (y^n) (z^4) (arch (z^4) U) (Fees.fee Fees.F3) Test.t8 := by
  refine ⟨s.family h hf,?_⟩
  intro q hq t ht
  have hv := s.atPrime q hq t ht
  have hp := s.p.prime q hq
  by_cases hb : m q (y^n)=0
  · refine ⟨Equiv.refl _,?_⟩
    intro i
    exact (s.r.mark h.hz i).zero_test h hv hp hb (hs i q hq t ht) i t
  · have h7 := seven hn hb
    obtain ⟨σ,hσ⟩ := s.r.assign h hv hp h7
    refine ⟨σ,?_⟩
    intro i
    exact (s.r.mark h.hz (σ i)).active_test h hp h7 (hs (σ i) q hq t ht) i t (hσ i)

def JetSource : Prop := ∀ (x z y n : ℕ), 7≤n → ∀ h : Input x z (y^n),
  Sums.all8 (y^n) (z^4) → ∀ U, Fiber8 U (y^n) (z^4) →
  ∃ (L : Subfield ℂ) (s : System L (y^n) z h.hz U), s.localData

theorem tests (src : JetSource) : Test.Source8 := by
  intro x z y n hn hp he ho hall U hu
  let h : Input x z (y^n) := ⟨hp,he,ho⟩
  obtain ⟨L,s,hs⟩ := src x z y n hn h hall U hu
  exact provideTests h hn hu s hs

theorem ofJets (src : JetSource) : Source := Test.read8 (tests src)
theorem readJets (src : JetSource) : Sums.Source8 := read (ofJets src)

end FC.Fibre.Octic
#check FC.Fibre.Octic.tests
#print axioms FC.Fibre.Octic.tests
#print axioms FC.Fibre.Octic.readJets
