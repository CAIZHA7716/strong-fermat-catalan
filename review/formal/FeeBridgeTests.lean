import FeeBridgeTail
import TestMark
import TwelveIntegral

/-! The same permutation tests as FC.Fibre.Test.Admits, with the fee
replaced by the actual per-mark comparisons. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FC.FeeBridge
open Fees Fibre Fibre.Test
variable {ι : Type} [Fintype ι]

def Reads {B C : ℕ} (p : Places B C) (gain adjust : ι → ℕ → ℕ → ℝ)
    (t : ℕ → ℕ → ℕ → ι → Check) :=
  ∀ q ∈ p.S, ∀ v ∈ p.above q, ∃ σ : Equiv.Perm ι,
    ∀ i, t q (B.factorization q) (C.factorization q) i (gain (σ i) q v) (adjust (σ i) q v)

def AdmitsAt (B C : ℕ) (P : Gain.Profile) (H : ℝ) (t : ℕ → ℕ → ℕ → ι → Check) :=
  ∃ (p : Places B C) (gain adjust : ι → ℕ → ℕ → ℝ) (height : ι → ℝ),
    (∀ i, AtPlaces p P (gain i) (height i)) ∧
    (∑ i, height i)+(∑ i, total p (adjust i)) ≤ (Fintype.card ι:ℝ)*H ∧
    Reads p gain adjust t

def AdmitsAll (B C : ℕ) (P : Gain.Profile) (H : ℝ) (t : ℕ → ℕ → ℕ → ι → Check) :=
  ∃ (p : Places B C) (raw adjust : ι → ℕ → ℕ → ℝ) (height : ι → ℝ),
    (∀ i, AllPrimes p P (raw i) (height i)) ∧
    (∀ i, Outside p (raw i)) ∧
    (∑ i, height i)+(∑ i, total p (adjust i)) ≤ (Fintype.card ι:ℝ)*H ∧
    Reads p (fun i => perUnit P (raw i)) adjust t

variable {B C : ℕ} {P : Gain.Profile} {L : List Interval} {H : ℝ}
    {t : ℕ → ℕ → ℕ → ι → Check}

theorem admit_at (m : Match P L) (h : AdmitsAt B C P H t) :
    Admits B C H (fee L) t := by
  obtain ⟨p,g,a,h,hc,hs,hr⟩ := h
  exact ⟨family m p g a h hc hs,hr⟩

theorem admit_all (m : Match P L) (h : AdmitsAll B C P H t) :
    Admits B C H (fee L) t := by
  obtain ⟨p,r,a,h,hc,hout,hs,hr⟩ := h
  exact ⟨family_all m p r a h hc hout hs,hr⟩

theorem plan_match (p : Local12.Plan) : Match (Fibre.PQ.profile p) (Local12.prof p) := by
  cases p
  · exact match_f
  · exact match_d4
  · exact match_f
  · exact match_w
  · exact match_f

end FC.FeeBridge
#print axioms FC.FeeBridge.plan_match
#print axioms FC.FeeBridge.admit_at
#print axioms FC.FeeBridge.admit_all
