import ATGLocalDerivative
import ATGLocalAway
import ATGLocalBridge

/-! Make the local models and atlas from period rings and compatible
field embeddings. Neither a logarithmic derivative nor an algebraic
lift nor a choice of coordinate brackets is an extra input. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet Spectral
variable {K : Type} [Field K] [NumberField K] {q l : ℕ}

structure PlaceRing (K : Type) [Field K] [NumberField K] (q l : ℕ) where
  E : Type
  [fieldE : Field E]
  v : Val E
  φ : K →+* E
  compatible : ∀ x, v (φ x)=Finite.val K q l x
  A : Type
  [ringA : CommRing A]
  [domainA : IsDomain A]
  p : Period A q v
  bij : Function.Bijective p.F

attribute [instance] PlaceRing.fieldE PlaceRing.ringA PlaceRing.domainA

namespace PlaceRing
variable (b : PlaceRing K q l)

def coordinates := Coordinates.choose b.p b.φ b.compatible

theorem normalized (hq : q.Prime) : Eqv b.v (q:b.E) 1 := by
  have he := Finite.normalized K hq l q hq.pos
  rw [hq.factorization,Finsupp.single_eq_same,Nat.cast_one] at he
  rw [Eqv,← map_natCast b.φ,b.compatible,he]

def firstOrder (hq : q.Prime) := b.p.thick hq (b.normalized hq)

def model (hq : q.Prime) : Model (Finite.val K q l) q where
  E := b.E
  j := b.coordinates.jet (b.firstOrder hq)
  A := b.A
  period := b.p
  bij := b.bij
  bracket := b.coordinates.s
  pure := b.coordinates.pure
  image := b.coordinates.image

theorem expansion (hq : q.Prime) {y : K} (hy : Ge (Finite.val K q l) y 0) :
    (b.firstOrder hq).algebraic b.φ y =
      (b.firstOrder hq).ι (b.coordinates.s y hy) +
      (b.firstOrder hq).eps (((b.model hq).chart y hy).D) :=
  b.coordinates.expansion (b.firstOrder hq) hy

end PlaceRing

abbrev PlaceRings (K : Type) [Field K] [NumberField K] :=
  ∀ q : ℕ, q.Prime → ∀ l∈Finite.above K q, PlaceRing K q l

namespace PlaceRings
variable (b : PlaceRings K)

def models : Models K := fun q hq l hl => (b q hq l hl).model hq

def atlas : Atlas K := b.models.atlas

theorem presented : Presented b.atlas := b.models.presented

theorem localLaw : ATG.localLaw b.atlas := b.models.localLaw

theorem input (h : SingleMark b.atlas) : ∃ T : Atlas K, Presented T ∧ SingleMark T :=
  b.models.input h

theorem law (h : SingleMark b.atlas) : Law K := b.models.of_single h

end PlaceRings

end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.PlaceRing.expansion
#print axioms FC.Fibre.ATG.Local.PlaceRings.presented
#print axioms FC.Fibre.ATG.Local.PlaceRings.localLaw
#print axioms FC.Fibre.ATG.Local.PlaceRings.input
