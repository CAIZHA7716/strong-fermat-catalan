import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! The only special Dirichlet value needed for the mod-six
alternative to the null-profile construction. The limits are taken
over complete blocks of three positive integers. -/
set_option autoImplicit false
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real Filter Topology Finset

def chi (n : ℕ) : ℝ := if n%3=1 then 1 else if n%3=2 then -1 else 0

def beta (N : ℕ) := ∑ m∈Icc 1 (3*N),chi m/m
def derivTerm (N : ℕ) := ∑ m∈Icc 1 (3*N),chi m*log m/m

def ratio := log (Gamma (2/3))-log (Gamma (1/3))

def BetaIdentity : Prop :=
  ∃ b z : ℝ, Tendsto beta atTop (𝓝 b) ∧ Tendsto derivTerm atTop (𝓝 z) ∧
      (eulerMascheroniConstant+log (2*π)+3*ratio)*b+z=0

end FC.Fibre.ATG.H.Six
