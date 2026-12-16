import Cubic
import Precise
import Complete

/-!
Entry point. Only implications are proved, not the five hypotheses.
The three geometric inputs still include the construction of the covers,
the local valuations/first coefficients, and the weighted comparison.
The literature and trace assumptions are not formalized here.
-/
set_option autoImplicit false
namespace FC
open Refined

theorem from_sources (lit : Literature) (f : Trace.FNS)
    (pq : SourcesPQ) (fs : Sources46) (s : Sources23) : Strong :=
  strong_wide lit f (geometryPQ pq) (geometry46 fs) (geometry23 s)

end FC
#print FC.Strong
#print FC.Solution
#print FC.Literature
#print FC.Trace.FNS
#print FC.Refined.SourcesPQ
#print FC.Refined.Sources46
#print FC.Refined.Sources23
#check FC.from_sources
#print axioms FC.Refined.geometryPQ
#print axioms FC.Refined.geometry46
#print axioms FC.Refined.geometry23
#print axioms FC.from_sources
