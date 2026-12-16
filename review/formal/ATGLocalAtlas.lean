import ATGLocal
import ATGLocalMinima

/-! A local model fixes the evaluation ring, the lift and the same
bracket as used for its coefficient at each integral algebraic chart.
The atlas is now constructed from the column minima. No separate
existence, choice of orders, or integrability of pivots is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet Spectral FC.Positive
open scoped Classical
variable {K : Type} [Field K] {ν : Val K} {q : ℕ}

structure Model (ν : Val K) (q : ℕ) where
  E : Type
  [fieldE : Field E]
  j : Lift ν E
  A : Type
  [ringA : CommRing A]
  [domainA : IsDomain A]
  period : Period A q j.w
  bij : Function.Bijective period.F
  bracket : ∀ y : K, Ge ν y 0 → A
  pure : ∀ y hy, period.br (bracket y hy)
  image : ∀ y hy, period.θ (bracket y hy)=j.φ y

attribute [instance] Model.fieldE Model.ringA Model.domainA

def Model.chart (m : Model ν q) (y : K) (hy : Ge ν y 0) : Chart m.period :=
  ⟨m.bracket y hy,m.pure y hy,m.j.φ y*m.j.L y⟩

def unused (q : ℕ) : Template q where
  pivot _ k _ u _ := (q:ℝ)^k*u
  moves _ k _ _ _ := by
    constructor
    · intro a b a' b' ha _
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (by positivity)
    intro a b t
    simp [mul_add]

variable [NumberField K]

abbrev Models (K : Type) [Field K] [NumberField K] :=
  ∀ q : ℕ, q.Prime → ∀ l∈Finite.above K q, Model (Finite.val K q l) q

def Models.atlas (m : Models K) : Atlas K := fun q l y =>
  if h : q.Prime ∧ l∈Finite.above K q ∧ Ge (Finite.val K q l) y 0 then
    let a := m q h.1 l h.2.1
    Classical.choose ((a.chart y h.2.2).exists_template h.1 (prime_value h.1 a.j) a.bij)
  else unused q

theorem Models.represents (m : Models K) (q : ℕ) (hq : q.Prime)
    (l : ℕ) (hl : l∈Finite.above K q) (y : K) (hy : Ge (Finite.val K q l) y 0) :
    ((m q hq l hl).chart y hy).Represents (m.atlas q l y) := by
  rw [Models.atlas,dite_eq_left (show q.Prime ∧ l∈Finite.above K q ∧
    Ge (Finite.val K q l) y 0 from ⟨hq,hl,hy⟩)]
  exact Classical.choose_spec _

theorem Models.presented (m : Models K) : Presented m.atlas := by
  intro q hq l hl
  let a := m q hq l hl
  exact ⟨a.E,a.fieldE,a.j,a.A,a.ringA,a.domainA,a.period,
    fun y hy => ⟨a.chart y hy,a.image y hy,rfl,m.represents q hq l hl y hy⟩⟩

theorem Models.localLaw (m : Models K) : ATG.localLaw m.atlas := m.presented.localLaw

theorem Models.law (m : Models K) (hg : globalLaw m.atlas) : Law K :=
  ⟨m.atlas,m.localLaw,hg⟩

end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.Models.atlas
#print axioms FC.Fibre.ATG.Local.Models.presented
#print axioms FC.Fibre.ATG.Local.Models.localLaw
