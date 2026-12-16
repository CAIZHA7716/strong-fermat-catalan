import Jet12Schedule
import SpectralSelect

/-! One 12-point realization for all five exponent schedules and
the split fourth powers. All raw inputs are individual evaluations
or the all-prime spectral comparison with those evaluations. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.Project12
open Jet Infinity12 Mark
variable {K : Type} [Field K] [CharZero K] {A B N : ℕ} {z w : K}
  {X : PairIdx 6 → K} {u : ℚ} {U : ℂ} {r : Schedule}

def menuAt (r : Schedule) (B : ℕ) (q : ℕ) := r.weights (B.factorization q)
def extraAt (B q : ℕ) := q=2 ∧ B.factorization q=5
def NoRational (u : ℚ) :=
  ∀ ζ V : ℂ, Mark.standard ζ → fiber12 V u → ¬RationalPoint ζ V

def OnOrbit (s : Spectral.PlacesData K B N) (z w : K)
    (X : PairIdx 6 → K) (r : Schedule) :=
  Spectral.Source s z w X r.profile (menuAt r B) (extraAt B)

def Realization (r : Schedule) (B N : ℕ) (u : ℚ) : Prop :=
  ∃ (L : Subfield ℂ) (s : Spectral.PlacesData L B N) (z w : L) (X : PairIdx 6 → L),
    Eisen z w ∧ Orbit u X ∧ Opposed X ∧ OnOrbit s z w X r

theorem read_support (s : Spectral.PlacesData K B N)
    (valid : r.Valid A B N) (hp : Primitive A B N) (hr : Ratio12 A B N u)
    (pair : Eisen z w) (o : Orbit u X) (opp : Opposed X)
    {raw : PairIdx 6 → ℕ → ℕ → ℝ}
    (read : Spectral.Reads s z w X r.profile (menuAt r B) (extraAt B) raw) :
    FeeBridge.Reads s.p (fun i => FeeBridge.perUnit r.profile (raw i))
      (adjust s.v z w X N) r.check := by
  intro q hq l hl
  obtain ⟨E,inst,j,hj⟩ := read.onSupport q hq l hl
  have hq' := s.p.prime q hq
  have h₀ := estimates j (s.normalized q hq' l hl) hq' pair hp hr valid.odd o opp
    (valid.left q) (valid.right q) valid.large (by rintro rfl;exact valid.unit)
  obtain ⟨τ,hτ⟩ := h₀
  refine ⟨τ,fun i => ?_⟩
  exact valid.verify hq' i ⟨(hj (τ i)).1,(hj (τ i)).2⟩ (hτ i)

theorem provide (valid : r.Valid A B N) (hp : Primitive A B N)
    (hr : Ratio12 A B N u) (hu : fiber12 U u) (hall : NoRational u)
    (fin : ∀ m, Choice.FiniteMenu (r.weights m)) (system : Realization r B N u) :
    Test.Admits B N (outer12 N U) (Fees.fee r.intervals) r.check := by
  obtain ⟨L,s,z,w,X,pair,o,opp,src⟩ := system
  obtain ⟨raw,read⟩ := Spectral.select s z w X r.profile (menuAt r B) (extraAt B)
    pair valid.support (fun q => fin _) src
  have h := all_raw valid.fee valid.support hp valid.odd hr pair o hall
    s.normalized s.positive (Spectral.arch s z w X) raw read.offSupport read.spectral
  exact Infinity12.admit_raw valid.fee hp hr hu pair o s.emb s.embeddings s.weight s.mass
    s.p s.v (fun q hq => s.normalized q (s.p.prime q hq)) raw h
    (read_support s valid hp hr pair o opp read)

end FC.Fibre.Project12
#print axioms FC.Fibre.Project12.read_support
#print axioms FC.Fibre.Project12.provide
