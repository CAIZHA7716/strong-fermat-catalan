import SieveBulk
import SieveData

set_option autoImplicit false

namespace SFC5.Sieve
open FC FC.Multiplicity SFC3.Route

theorem finite : Joint.Finite := by
  intro j x y hb hl
  cases j
  · exact rectangle0 primes0 local0 bulk0 hb hl
  · exact rectangle1 primes1 local1 bulk1 hb hl

theorem bruin (h2 : Spectral 2) (sp : Joint.Both) (lift : QuinticLift) :
    FC.Papers.Bruin :=
  Joint.bruin_of_comparison h2 sp lift finite

theorem strong (s : CubicRows) (ht : Tail) (mixed : Mixed) (noSquare : NoSquare)
    (h1 : Spectral 1) (h2 : Spectral 2) (sp : Joint.Both) (lift : QuinticLift) :
    FC.Strong :=
  Joint.strong s ht mixed noSquare h1 h2 sp lift finite

end SFC5.Sieve

#check SFC5.Sieve.finite
#check SFC5.Sieve.bruin
#check SFC5.Sieve.strong
#print axioms SFC5.Sieve.finite
#print axioms SFC5.Sieve.bruin
#print axioms SFC5.Sieve.strong
