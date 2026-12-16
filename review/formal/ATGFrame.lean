import NumberFieldFinite
import SpectralEisen
import DJetChoices
import OcticJetChoices

/-! A field-level input, independent of the Diophantine equation.
It distinguishes local outputs on rational shifts from the one
global comparison. Only two determinant-one metrics are used.
The actual number field places and their weights are fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.ATG
open Jet Spectral

inductive Metric where
  | hex
  | euclid

def metricLog : Metric → ℂ → ℂ → ℝ
  | .hex, X, Y => Real.log ‖Infinity24.applied X Y‖
  | .euclid, X, Y => Real.log (‖X‖^2+‖Y‖^2)/2

def line (g : Metric) (a : ℤ × ℤ) := metricLog g a.1 a.2

variable {K : Type} [Field K]

def direction (g : Metric) (P : Gain.Profile) (X Y y : K) (u S : ℝ) :=
  ∃ a b : ℤ × ℤ,
    (a.1*b.2-a.2*b.1=1 ∨ a.1*b.2-a.2*b.1= -1) ∧
    (∃ t : K, t≠0 ∧ X=t*(a.1+y*b.1) ∧ Y=t*(a.2+y*b.2)) ∧
    (∀ (v : Val K) (q : ℕ), Jet.Normal v q → min (v (a.1:K)) (v (a.2:K))=0) ∧
    max (line g a) (-Choice.massB P/2)*u=S*u

def nonrational (X Y : K) :=
  ∀ φ : K →+* ℂ, ¬∃ a b : ℚ, (a≠0 ∨ b≠0) ∧ (a:ℂ)*φ Y=b*φ X

abbrev Atlas (K : Type) := (q : ℕ) → ℕ → K → Positive.Template q

def value (T : Atlas K) (P : Gain.Profile) (q l : ℕ) (y : K) (u S : ℝ) :=
  (((T q l y).column P).amount u-S*u)*lg q

variable [NumberField K]

def localLaw (T : Atlas K) :=
  ∀ q : ℕ, Nat.Prime q → ∀ l∈Finite.above K q,
    ∃ (E : Type) (_ : Field E) (j : Lift (Finite.val K q l) E),
    ∀ y, Ge (Finite.val K q l) y 0 → ∀ P, Positive.Supported P →
      let Y := j.φ y
      let Z := Y*j.L y
      let t := T q l y
      t.rows P j.w Y Z ∧
      (q<5 → t.upper P j.w Y Z) ∧
      (q=2 → P=Gain.d5 → t.shifted P j.w Y Z)

def admissible (g : Metric) (P : Gain.Profile) (X Y : K)
    (y : ℕ → ℕ → K) (u S : ℕ → ℕ → ℝ) :=
  ∃ support : Finset ℕ, ∀ q : ℕ, Nat.Prime q → ∀ l∈Finite.above K q,
    Ge (Finite.val K q l) (y q l) 0 ∧ 0≤u q l ∧
    (q∉support → u q l=0) ∧ direction g P X Y (y q l) (u q l) (S q l)

def height (g : Metric) (X Y : K) :=
  (∑ φ : K →+* ℂ, metricLog g (φ X) (φ Y))/(Module.finrank ℚ K:ℝ) -
  Tail.sumAll (Finite.finitePlaces K 1 1 1)
    (fun q l => (min (Finite.val K q l X) (Finite.val K q l Y)).untop₀)

def globalLaw (T : Atlas K) :=
  ∀ P, Positive.Supported P → ∀ (g : Metric) (X Y : K), nonrational X Y →
    ∀ y u S, admissible g P X Y y u S →
      FeeBridge.AllPrimes (Finite.finitePlaces K 1 1 1) P
        (fun q l => value T P q l (y q l) (u q l) (S q l)) (height g X Y)

def Law (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ T : Atlas K, localLaw T ∧ globalLaw T

def Principle : Prop :=
  ∀ L : Subfield ℂ, ∀ [NumberField L] [IsGalois ℚ L], Law L

end FC.Fibre.ATG
#check FC.Fibre.ATG.Principle
#print axioms FC.Fibre.ATG.height
