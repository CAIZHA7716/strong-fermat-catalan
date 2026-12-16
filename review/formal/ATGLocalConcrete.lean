import ATGLocalCentreValue
import ATGLocalCentreAll
import ATGLocalSource

/-! Canonical local inputs for every number field. Each field of
values is ℂ_q, each integral period ring the Witt vectors of its
pretilt. The only hypothesis in the last two statements is a global
inequality for this single, fixed atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace FC.Fibre.ATG.Local.Cp
open Jet Spectral
variable (K : Type) [Field K] [NumberField K]

theorem exists_embed (q : ℕ) [hq : Fact q.Prime] (l : ℕ) :
    ∃ φ : K →+* ℂ_[q], ∀ x, val q (φ x)=Finite.val K q l x := by
  let Q : Nat.Primes := ⟨q,hq.out⟩
  let P := Finite.prime K Q l
  have : P.val.IsPrime := P.prop.1
  have : P.val.LiesOver (baseI q) := P.prop.2
  obtain ⟨φ,hφ⟩ := select (q:=q) P.val
  refine ⟨φ,fun x => ?_⟩
  rw [show Finite.val K q l=Finite.valuation K Q P from Finite.val_eq K Q l]
  exact centred_compatible P hφ x

def embed (q : ℕ) [Fact q.Prime] (l : ℕ) := Classical.choose (exists_embed K q l)

theorem embed_value (q : ℕ) [Fact q.Prime] (l : ℕ) (x : K) :
    val q (embed K q l x)=Finite.val K q l x :=
  Classical.choose_spec (exists_embed K q l) x

def place (q : ℕ) [Fact q.Prime] (l : ℕ) : PlaceRing K q l where
  E := ℂ_[q]
  v := val q
  φ := embed K q l
  compatible := embed_value K q l
  A := Inf q
  p := period q
  bij := period_bij

def rings : PlaceRings K := by
  intro q hq l _
  have : Fact q.Prime := ⟨hq⟩
  exact place K q l

def atlas : Atlas K := (rings K).atlas

theorem actual : (rings K).Actual (atlas K) := (rings K).actual

theorem presented : Presented (atlas K) := (rings K).presented

theorem localLaw : ATG.localLaw (atlas K) := (rings K).localLaw

theorem input (h : SingleMark (atlas K)) : ∃ T : Atlas K, Presented T ∧ SingleMark T :=
  ⟨atlas K,presented K,h⟩

theorem law (h : SingleMark (atlas K)) : Law K := h.law (presented K)

end FC.Fibre.ATG.Local.Cp
#print axioms FC.Fibre.ATG.Local.Cp.exists_embed
#print axioms FC.Fibre.ATG.Local.Cp.actual
#print axioms FC.Fibre.ATG.Local.Cp.presented
#print axioms FC.Fibre.ATG.Local.Cp.localLaw
#print axioms FC.Fibre.ATG.Local.Cp.input
#print axioms FC.Fibre.ATG.Local.Cp.law
