import FeeBridgeFamily

/-! From an all-prime inequality to the finite set retained in a
Fibre comparison. Outside this set only a nonnegative weighted mean
of the raw gains is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FC.FeeBridge
open Real MeasureTheory Set Fees Fibre
variable {B C : ℕ} {L : List Interval} {P : Gain.Profile}
    {p : Places B C} {raw : ℕ → ℕ → ℝ} {H : ℝ}

def term (p : Places B C) (P : Gain.Profile) (raw : ℕ → ℕ → ℝ) (q : ℕ) :=
  if Nat.Prime q then
    weighted p (fun r v => raw r v - oneCharge (rev P) r / 2) q else 0

def AllPrimes (p : Places B C) (P : Gain.Profile) (raw : ℕ → ℕ → ℝ) (H : ℝ) :=
  Summable (term p P raw) ∧
  ∃ η : ℝ × ℝ → ℝ, Measurable η ∧ (∀ z ∈ quad, |η z|≤1) ∧
    (∑' q, term p P raw q) ≤
      R (rev P)*H+(CP (rev P)+signedReflection (rev P) η)/2

def Outside (p : Places B C) (raw : ℕ → ℕ → ℝ) :=
  ∀ q, Nat.Prime q → q∉p.S → 0≤weighted p raw q

theorem outside_of_local
    (h : ∀ q, Nat.Prime q → q∉p.S → ∀ v∈p.above q, 0≤p.weight q v ∧ 0≤raw q v) :
    Outside p raw := by
  intro q hq hs
  apply Finset.sum_nonneg
  intro v hv
  exact mul_nonneg (h q hq hs v hv).1 (h q hq hs v hv).2

theorem outside_of_zero
    (h : ∀ q, Nat.Prime q → q∉p.S → ∀ v∈p.above q, raw q v=0) :
    Outside p raw := by
  intro q hq hs
  exact le_of_eq (Finset.sum_eq_zero fun v hv => mul_eq_zero_of_right _ (h q hq hs v hv)).symm

theorem tail_eq (m : Match P L) {q : ℕ} (hq : Nat.Prime q) (hs : q∉p.S) :
    term p P raw q = weighted p raw q := by
  have hp : 5≤q := by
    have h2 : q≠2 := fun he => hs (he.symm ▸ p.two)
    have h3 : q≠3 := fun he => hs (he.symm ▸ p.three)
    have h4 : q≠4 := by intro he; subst q; exact (by decide : ¬Nat.Prime 4) hq
    have := hq.two_le
    omega
  simp only [term,hq,ite_true,weighted,oneCharge_zero m.reversed hp,zero_div,sub_zero]

theorem restrict (m : Match P L) (h : AllPrimes p P raw H) (hout : Outside p raw) :
    RawAt p P raw H := by
  obtain ⟨hs,η,hm,hb,hc⟩ := h
  have hn (q : ℕ) (hq : q∉p.S) : 0≤term p P raw q := by
    by_cases hq' : Nat.Prime q
    · rw [tail_eq m hq' hq]
      exact hout q hq' hq
    · simp only [term,hq',ite_false,le_refl]
  refine ⟨η,hm,hb,le_trans (le_of_eq ?_) ((hs.sum_le_tsum p.S hn).trans hc)⟩
  exact Finset.sum_congr rfl fun q hq => by simp only [term,p.prime q hq,ite_true]

theorem compare_all (m : Match P L) (h : AllPrimes p P raw H) (hout : Outside p raw) :
    total p (perUnit P raw) ≤ H + fee L := raw_compare m (restrict m h hout)

variable {ι : Type} [Fintype ι]

def family_all (m : Match P L) (p : Places B C) (raw adjust : ι → ℕ → ℕ → ℝ)
    (height : ι → ℝ) (hc : ∀ i, AllPrimes p P (raw i) (height i))
    (hout : ∀ i, Outside p (raw i))
    (hs : (∑ i, height i) + (∑ i, total p (adjust i)) ≤ (Fintype.card ι : ℝ)*H) :
    Family B C ι H (fee L) :=
  family m p (fun i => perUnit P (raw i)) adjust height
    (fun i => raw_atPlaces m (restrict m (hc i) (hout i))) hs

end FC.FeeBridge
#print axioms FC.FeeBridge.compare_all
#print axioms FC.FeeBridge.family_all
