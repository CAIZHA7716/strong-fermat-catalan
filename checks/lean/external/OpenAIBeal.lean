import Basis
import OAI.NumberTheory.Beal.GCD

/-!
Optional adapter to the solution module selected by
openai/math at d8a83e95f2784780115951f4e26343f0de305676,
lean/ComparatorChallenges/Beal.json.

This file needs a single compatible Lean environment containing both
the local Basis and the external solution with its transitive imports.
The main project does not import this optional module.
-/
set_option autoImplicit false

namespace FC.OpenAIBeal

/-- The two statements have definitionally equal bodies. -/
theorem statement_eq : BealConjecture.bealConjecture = FC.BealStatement := rfl

/-- This step only changes the name of the proposition. -/
theorem adapt (proof : BealConjecture.bealConjecture) : FC.BealStatement := proof

/-- The proof term comes from the solution's GCD module. -/
theorem beal : FC.BealStatement := adapt BealConjecture.beal_conjecture

/-- The existing local reduction covers all three possible orientations. -/
theorem large_exponents (i j k : ℕ) (hi : 3 ≤ i) (hj : 3 ≤ j) (hk : 3 ≤ k) :
    FC.Excludes i j k :=
  FC.beal_covers beal i j k hi hj hk

end FC.OpenAIBeal

#print axioms FC.OpenAIBeal.statement_eq
#print axioms FC.OpenAIBeal.adapt
#print axioms BealConjecture.beal_conjecture
#print axioms FC.OpenAIBeal.beal
#print axioms FC.OpenAIBeal.large_exponents
