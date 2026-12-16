import OpenAIUniform
import CampanaRows
import CampanaCoefficients

/-!
Synthesis for the extended paper. The four closing arguments are named
mathematical propositions, independent of the ten-value statement.
See CampanaRows for their exact types and the accompanying computations.
-/
set_option autoImplicit false
namespace FC
open Fibre Campana

theorem strong_via_descent (g : ATG.Geometric) (fr : Papers.AllTraces)
    (s : FiveRows) (t : TenthHeight) (tf : TenthFinite)
    (h : FifthComparison) (f : FifthFinite) : Strong :=
  strong_common g (s.restrict g t tf h f) fr

end FC
#check FC.strong_via_descent
#print axioms FC.strong_via_descent
#check FC.Campana.Inputs.uniform
#print axioms FC.Campana.Inputs.uniform
#check FC.Campana.Inputs.signed
#print axioms FC.Campana.Inputs.signed
#print FC.Campana.Inputs
#print FC.Campana.Resolved
#print FC.Campana.FiveRows
#print FC.Campana.TenthHeight
#print FC.Campana.TenthFinite
#print FC.Campana.FifthComparison
#print FC.Campana.FifthFinite
