import Assemble
import Trace17
import Trace19
import Trace23

/-!
An end-to-end *conditional* theorem. The arithmetic of the finite
searches is computed inside Lean via native_decide. External mathematics
is named in the hypotheses, not added as axioms.
-/
set_option autoImplicit false
namespace FC

theorem trace_of_fns (f : Trace.FNS) : FiniteTrace := by
  intro p a b c hp hu pr hc hcap hb hbits prim
  have hq := (prime_iff p).mp pr
  rcases prime_gap hp pr with h|h|h
  · exact Trace.batch_sound f Trace.pass17 hp hp (by omega) hq hc hcap hb hbits prim
  · exact Trace.batch_sound f Trace.pass19 hp (by omega) (by omega) hq hc hcap hb hbits prim
  · exact Trace.batch_sound f Trace.pass23 hp h hu hq hc hcap hb hbits prim

theorem strong_wide (lit : Literature) (f : Trace.FNS)
    (pq : LooseGeometryPQ) (fs : Uniform.Geometry)
    (geo : UniformGeometry23) : Strong :=
  conditional_wide lit pq fs geo (trace_of_fns f)

theorem strong_tight (lit : Literature) (f : Trace.FNS)
    (pq : UniformGeometryPQ) (fs : Uniform.Geometry)
    (geo : UniformGeometry23) : Strong :=
  conditional_tight lit pq fs geo (trace_of_fns f)

/-- The alternative where the fourth-power family and (2,5,6) are taken
from earlier classifications. It does not need Uniform.Geometry. -/
theorem strong_classical (lit : Literature) (f : Trace.FNS)
    (pq : LooseGeometryPQ) (fs : FourSix) (geo : UniformGeometry23) : Strong :=
  strong_of_inputs (assemble lit (from_loose pq) fs geo (trace_of_fns f))

end FC
#print FC.Strong
#print FC.Solution
#check FC.strong_wide
#check FC.strong_tight
#check FC.strong_classical
#print axioms FC.trace_of_fns
#print axioms FC.strong_wide
#print axioms FC.strong_tight
#print axioms FC.strong_classical
