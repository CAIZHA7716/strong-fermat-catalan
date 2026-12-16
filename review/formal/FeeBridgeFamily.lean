import FeeBridgeComparison
import Fibre

/-! Passage from a single comparison at the finite places to the
normalized hypothesis used by FC.Fibre.Family. The primes in the
comparison must include 2 and 3. No lower bound is assumed here. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.FeeBridge
open Real MeasureTheory Set Fees Fibre

def oneCharge (L : List Interval) (q : ℕ) :=
  (∑' k : ℕ, Hcontact L ((q^(k+1) : ℕ):ℝ)) * lg q

variable {B C : ℕ} {L : List Interval} {P : Gain.Profile}
    {p : Places B C} {f : ℕ → ℕ → ℝ} {H : ℝ}

theorem oneCharge_zero (h : Good L) {q : ℕ} (hq : 5≤q) :
    oneCharge L q = 0 := by
  have he : (fun k : ℕ => Hcontact L ((q^(k+1) : ℕ):ℝ))=fun _ => (0:ℝ) := by
    funext k
    have hn := hq.trans (Nat.le_self_pow (by omega : k+1≠0) q)
    have hp : (5:ℝ)≤((q^(k+1) : ℕ):ℝ) := by exact_mod_cast hn
    rw [contact_eval h (by linarith : 0<((q^(k+1) : ℕ):ℝ))]
    exact allpairs_zero fun I hi J hj => scalar_vanish (h I hi) (h J hj) hp
  rw [oneCharge,he,tsum_zero,zero_mul]

theorem sum_charges (p : Places B C) (h : Good L) :
    (∑ q ∈ p.S, oneCharge L q)=charges L := by
  change _ = ∑' q : ℕ, if Nat.Prime q then oneCharge L q else 0
  rw [tsum_eq_sum (s:=p.S)]
  · exact Finset.sum_congr rfl fun q hq => by simp only [p.prime q hq,ite_true]
  intro q hq
  split
  · next hpr =>
    apply oneCharge_zero h
    have h2 : q≠2 := fun he => hq (he.symm ▸ p.two)
    have h3 : q≠3 := fun he => hq (he.symm ▸ p.three)
    have h4 : q≠4 := by intro he; subst q; exact (by decide : ¬Nat.Prime 4) hpr
    have := hpr.two_le
    omega
  · rfl

def debit (L : List Interval) (f : ℕ → ℕ → ℝ) (q v : ℕ) :=
  R L * f q v * lg q - oneCharge L q / 2

def before (p : Places B C) (L : List Interval) (f : ℕ → ℕ → ℝ) :=
  ∑ q ∈ p.S, weighted p (debit L f) q

theorem debit_eq (p : Places B C) (L : List Interval) (f : ℕ → ℕ → ℝ)
    (q : ℕ) (hq : q∈p.S) :
    weighted p (debit L f) q = R L * (weighted p f q * lg q) - oneCharge L q / 2 := by
  calc
    _ = ∑ v ∈ p.above q, (R L * (p.weight q v*f q v*lg q) -
        p.weight q v * (oneCharge L q/2)) := by
      apply Finset.sum_congr rfl
      intro v _
      unfold debit
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,← Finset.sum_mul,
        p.unitMass q hq,one_mul]
      rfl

theorem before_eq (p : Places B C) (h : Good L) (f : ℕ → ℕ → ℝ) :
    before p L f = R L * total p f - charges L/2 := by
  unfold before total
  rw [Finset.sum_congr rfl (debit_eq p L f),Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_div,sum_charges p h]

/-- The original comparison with a single height and the scalar term
subtracted over each place. f is already measured per unit mass and
per log q. Height adjustments are accounted for separately. -/
def AtPlaces (p : Places B C) (P : Gain.Profile) (f : ℕ → ℕ → ℝ) (H : ℝ) : Prop :=
  ∃ η : ℝ × ℝ → ℝ, Measurable η ∧ (∀ z ∈ quad, |η z|≤1) ∧
    before p (rev P) f ≤ R (rev P)*H+(CP (rev P)+signedReflection (rev P) η)/2

theorem compare (m : Match P L) (hc : AtPlaces p P f H) :
    total p f≤H + fee L := by
  obtain ⟨η,hm,hb,hc⟩ := hc
  rw [before_eq p m.reversed f,total_eq P m.reversed] at hc
  have hr := total_eq P m.reversed
  have h : Compared P ((Gain.mass P:ℝ) * total p f) H :=
    ⟨η,hm,hb,by rw [hr]; exact hc⟩
  have ht := normalize_fee m h
  rwa [mul_div_cancel_left₀ _ m.pos.ne'] at ht

/-- In the raw gain, the flag cost has been subtracted, but neither
the scalar term nor the logarithm or mass has been absorbed. -/
def perUnit (P : Gain.Profile) (raw : ℕ → ℕ → ℝ) (q v : ℕ) :=
  raw q v / ((Gain.mass P:ℝ) * lg q)

def RawAt (p : Places B C) (P : Gain.Profile) (raw : ℕ → ℕ → ℝ) (H : ℝ) : Prop :=
  ∃ η : ℝ × ℝ → ℝ, Measurable η ∧ (∀ z ∈ quad, |η z|≤1) ∧
    (∑ q ∈ p.S, weighted p (fun r v => raw r v - oneCharge (rev P) r / 2) q) ≤
      R (rev P)*H+(CP (rev P)+signedReflection (rev P) η)/2

theorem raw_atPlaces {raw : ℕ → ℕ → ℝ} (m : Match P L) (hc : RawAt p P raw H) :
    AtPlaces p P (perUnit P raw) H := by
  obtain ⟨η,hm,hb,hc⟩ := hc
  refine ⟨η,hm,hb,le_trans (le_of_eq ?_) hc⟩
  apply Finset.sum_congr rfl
  intro q hq
  have hq1 : (1:ℝ)<q := by exact_mod_cast (p.prime q hq).one_lt
  have hlog : 0 < lg q := log_pos hq1
  apply Finset.sum_congr rfl
  intro v _
  unfold debit perUnit
  rw [total_eq P m.reversed]
  field_simp [m.pos.ne',hlog.ne']

theorem raw_compare {raw : ℕ → ℕ → ℝ} (m : Match P L) (hc : RawAt p P raw H) :
    total p (perUnit P raw) ≤ H + fee L := compare m (raw_atPlaces m hc)

variable {ι : Type} [Fintype ι]

def family (m : Match P L) (p : Places B C) (gain adjust : ι → ℕ → ℕ → ℝ)
    (height : ι → ℝ) (hc : ∀ i, AtPlaces p P (gain i) (height i))
    (hs : (∑ i, height i) + (∑ i, total p (adjust i)) ≤ (Fintype.card ι : ℝ)*H) :
    Family B C ι H (fee L) where
  toPlaces := p
  gain := gain
  adjust := adjust
  height := height
  compare i := compare m (hc i)
  heights := hs

end FC.FeeBridge
#print axioms FC.FeeBridge.sum_charges
#print axioms FC.FeeBridge.compare
#print axioms FC.FeeBridge.raw_compare
#print axioms FC.FeeBridge.family
