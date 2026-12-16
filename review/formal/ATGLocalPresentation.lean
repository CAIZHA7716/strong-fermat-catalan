import ATGLocalMoves
import ATGFrame

/-! An atlas is represented on a common period ring at each place.
Each template consists of the actual least valuations of all admissible
columns with the previous lexicographic layers zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet Spectral
variable {K : Type} [Field K] [NumberField K]

def Presented (T : Atlas K) :=
  ∀ q : ℕ, Nat.Prime q → ∀ l∈Finite.above K q,
    ∃ (E : Type) (_ : Field E) (j : Lift (Finite.val K q l) E)
      (A : Type) (_ : CommRing A) (_ : IsDomain A) (p : Period A q j.w),
      ∀ y, Ge (Finite.val K q l) y 0 →
        ∃ r : Chart p, r.Y=j.φ y ∧ r.D=j.φ y*j.L y ∧ r.Represents (T q l y)

theorem prime_value {q l : ℕ} (hq : q.Prime) {E : Type} [Field E]
    (j : Lift (Finite.val K q l) E) : Eqv j.w (q:E) 1 := by
  have he := Finite.normalized K hq l q hq.pos
  rw [hq.factorization,Finsupp.single_eq_same,Nat.cast_one] at he
  rw [Eqv,← map_natCast j.φ,j.compatible,he]

end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.Presented
