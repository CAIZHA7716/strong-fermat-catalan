import JetSystem12
import IndependentCases

/-! The exponential families and the two residual signatures use
the same twelve-point estimate, with different weight schedules. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Fibre.Project12
open Jet Infinity12 Local12 Refined Fifth

def WideSource : Prop :=
  ∀ p a B N, Primitive (a^2) B N → Orders (start p) B → Orders 5 N →
    (p=Plan.dyadic → Orders 7 N) → eligible p (B.factorization 2) →
    ∀ u, Ratio12 (a^2) B N u → Realization (standard p) B N u

def FourthSource : Prop :=
  ∀ n a f d e x y, 6≤n → Factors.Pair n (a^2) f d e x y →
    ∀ u, Ratio12 ((3-f)*a^2) (max d e) (min d e) u →
      Realization (quartic n) (max d e) (min d e) u

theorem WideSource.tests (s : WideSource) : Test.PQ.Source := by
  intro p a B N hp hb hc hd he u U hr hu hall
  exact provide (valid_pq hp hb hc hd he) hp hr hu hall
    (Choice.finite12 p) (s p a B N hp hb hc hd he u hr)

theorem FourthSource.tests (s : FourthSource) : Test.Source4 := by
  intro n a f d e x y hn hp u U hr hu hall
  exact provide (valid_quartic hn hp) (Uniform.ordered hp.prim).1 hr hu hall
    (Choice.finite_fourth n) (s n a f d e x y hn hp u hr)

theorem WideSource.outer (s : WideSource) : OuterPQ := Test.PQ.read s.tests
theorem FourthSource.read (s : FourthSource) : Quartic.Source :=
  Fourth.read (Test.read4 s.tests)

theorem WideSource.high (s : WideSource) {p q : ℕ} (hp : 5≤p) (hq : 7≤q) :
    Excludes 2 p q := Cases.high s.outer hp hq

theorem WideSource.both (s : WideSource) {p q : ℕ} (hp : 6≤p) (hq : 6≤q) :
    Excludes 2 p q := by
  intro a b c h
  exact check56_sound checked56 hp hq h (wide_high (geometryPQ (sourcesPQ s.outer)) hp hq h)

theorem WideSource.five (s : WideSource) {q : ℕ} (hq : 7≤q) :
    Excludes 2 5 q := by
  intro a b c h
  exact check115_sound checked115 long_checked hq h
    (wide_five (geometryPQ (sourcesPQ s.outer)) hq h)

end FC.Fibre.Project12
#check FC.Fibre.Project12.WideSource.high
#check FC.Fibre.Project12.WideSource.both
#print axioms FC.Fibre.Project12.WideSource.outer
#print axioms FC.Fibre.Project12.FourthSource.read
#print axioms FC.Fibre.Project12.WideSource.high
#print axioms FC.Fibre.Project12.WideSource.both
#print axioms FC.Fibre.Project12.WideSource.five
