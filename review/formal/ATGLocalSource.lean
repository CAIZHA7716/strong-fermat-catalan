import ATGLocalSlotValues

/-! An atlas taken directly from the shifted quotient readings of H
has the local presentation needed by the application. The converse
holds for the canonical atlas built from each family of place rings. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet Spectral FC.Positive
variable {K : Type} [Field K] [NumberField K] {q l : ℕ}

def PlaceRing.actual (b : PlaceRing K q l) (hq : q.Prime) (y : K) (t : Template q) :=
  ∀ M∈patterns, ∀ k≤2, ∀ j<arity M k, ∀ u w,
    IsLeast ((b.firstOrder hq).slotValues (b.normalized hq) b.bij b.φ y M k j u w)
      (t.pivot M k j u w)

theorem PlaceRing.actual_of_represents (b : PlaceRing K q l) (hq : q.Prime)
    {y : K} (hy : Ge (Finite.val K q l) y 0) {t : Template q}
    (ht : ((b.model hq).chart y hy).Represents t) : b.actual hq y t :=
  Thick.slot_least (b.normalized hq) b.bij
    (r:=(b.model hq).chart y hy) (b.expansion hq hy) ht

theorem PlaceRing.actual.represents {b : PlaceRing K q l} {hq : q.Prime}
    {y : K} (hy : Ge (Finite.val K q l) y 0) {t : Template q}
    (h : b.actual hq y t) : ((b.model hq).chart y hy).Represents t := by
  obtain ⟨s,hs⟩ := ((b.model hq).chart y hy).exists_template hq (b.normalized hq) b.bij
  have he := b.actual_of_represents hq hy hs
  intro M hm k hk j hj u w
  rw [(h M hm k hk j hj u w).unique (he M hm k hk j hj u w)]
  exact hs M hm k hk j hj u w

namespace PlaceRings

def Actual (b : PlaceRings K) (T : Atlas K) :=
  ∀ q : ℕ, ∀ hq : q.Prime, ∀ l, ∀ hl : l∈Finite.above K q, ∀ y : K,
    Ge (Finite.val K q l) y 0 → (b q hq l hl).actual hq y (T q l y)

theorem actual (b : PlaceRings K) : b.Actual b.atlas := by
  intro q hq l hl y hy
  exact (b q hq l hl).actual_of_represents hq hy (b.models.represents q hq l hl y hy)

variable {b : PlaceRings K} {T : Atlas K}

theorem Actual.presented (h : b.Actual T) : Presented T := by
  intro q hq l hl
  let a := (b q hq l hl).model hq
  exact ⟨a.E,a.fieldE,a.j,a.A,a.ringA,a.domainA,a.period,fun y hy =>
    ⟨a.chart y hy,a.image y hy,rfl,(h q hq l hl y hy).represents hy⟩⟩

theorem Actual.read_eq (h : b.Actual T) (hq : q.Prime) (hl : l∈Finite.above K q)
    {y : K} (hy : Ge (Finite.val K q l) y 0) {P : Gain.Profile}
    (hs : Supported P) (z : ℝ) (k j : ℕ) :
    ((T q l y).column P).read z k j=((b.atlas q l y).column P).read z k j :=
  ((h q hq l hl y hy).represents hy).read_eq
    ((b.actual q hq l hl y hy).represents hy) hs z k j

theorem Actual.input (h : b.Actual T) (hs : SingleMark T) :
    ∃ T : Atlas K, Presented T ∧ SingleMark T :=
  ⟨T,h.presented,hs⟩

theorem Actual.law (h : b.Actual T) (hs : SingleMark T) : Law K :=
  hs.law h.presented

end PlaceRings
end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.PlaceRings.actual
#print axioms FC.Fibre.ATG.Local.PlaceRings.Actual.presented
#print axioms FC.Fibre.ATG.Local.PlaceRings.Actual.input
#print axioms FC.Fibre.ATG.Local.PlaceRings.Actual.law
