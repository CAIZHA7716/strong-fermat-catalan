import SpectralSelect
import Jets23

/-! From single-column comparisons at the 24 marks to the
24-mark system. No choice of a maximizing column is supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.Project24
open Jet Refined

def OnRoots {K : Type} [Field K] {B N : ℕ} (s : Spectral.PlacesData K B N)
    (z w : K) (X : Fin 4 → PairIdx 3 → K) :=
  Spectral.Source s z w (fun i : Quad => X i.1 i.2) Gain.f
    (fun q => menu24 (B.factorization q)) (fun _ => False)

def Realization (t : ℤ) (B N : ℕ) : Prop :=
  ∃ (L : Subfield ℂ) (s : Spectral.PlacesData L B N)
    (z w : L) (X : Fin 4 → PairIdx 3 → L) (W : Fin 4 → L),
    Eisen z w ∧ Split4 (((t:ℚ)/N:ℚ):L) X W ∧ Paired X ∧ OnRoots s z w X

def Source (k : ℕ) : Prop :=
  ∀ a b c n : ℕ, k≤n → Primitive (a^2) (b^3) (c^n) →
    mx (a^2) (b^3) (c^n) ≤ 2*b^3 →
    ∀ t : ℤ, t.natAbs=b^3 → (((c^n:ℕ):ℤ)-t).natAbs=a^2 →
      Realization t (b^3) (c^n)

theorem Source.toJets {k : ℕ} (src : Source k) : JetSource k := by
  intro a b c n hn hp hm t ht heq
  obtain ⟨L,s,z,w,X,W,pair,o,opp,sp⟩ := src a b c n hn hp hm t ht heq
  obtain ⟨raw,read⟩ := Spectral.select s z w (fun i : Quad => X i.1 i.2) Gain.f
    (fun q => menu24 ((b^3).factorization q)) (fun _ => False) pair
    Positive.supported_f (fun q => Choice.finite24 _) sp
  let u : System L t (b^3) (c^n) := ⟨z,w,pair,X,W,o,opp,s.p,s.v,s.normalized,
    s.positive,s.embeddings,s.emb,s.weight,s.nonneg,s.mass,raw⟩
  refine ⟨L,u,?_,read.offSupport,read.spectral⟩
  intro q hq l hl
  obtain ⟨E,inst,j,h⟩ := read.onSupport q hq l hl
  exact ⟨E,inst,j,fun i => (h i).1⟩

end FC.Fibre.Project24
#print axioms FC.Fibre.Project24.Source.toJets
