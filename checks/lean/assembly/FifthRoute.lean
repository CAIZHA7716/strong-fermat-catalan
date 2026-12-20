import FifthLocal
import TraceFree

/- Feed both fifth-power conclusions into the previously checked reduction.
   The cubic rows, the tail, mixed exclusions and the no-square theorem
   remain explicit arguments. -/
set_option autoImplicit false
namespace SFC5
open FC FC.Multiplicity FC.Papers SFC3.Route

structure CubicRows : Prop where
  sevenDirect : Direct 7 seven
  eightDirect : Direct 8 eight
  eightReverse : Reverse 8 revEight
  nineDirect : Direct 9 nine
  tenDirect : Direct 10 basic
  tenReverse : Reverse 10 []
  elevenDirect : AtEleven

theorem signed (s : CubicRows) (h1 : Spectral 1) (h2 : Spectral 2)
    (sp : EvenSpectral) (lift : QuinticLift) (fin : FiniteProjection) : SignedRows where
  equalFifth := equal_of_comparison h1
  bruin := bruin_of_comparison h2 sp lift fin
  pss := s.sevenDirect
  bruin8 := s.eightDirect
  reverse8 := s.eightReverse
  bruin9 := s.nineDirect
  brown := s.tenDirect
  dahmen := s.tenReverse
  eleven := s.elevenDirect

theorem strong (s : CubicRows) (ht : Tail) (mixed : Mixed) (noSquare : NoSquare)
    (h1 : Spectral 1) (h2 : Spectral 2) (sp : EvenSpectral)
    (lift : QuinticLift) (fin : FiniteProjection) : FC.Strong :=
  SFC3.Route.strong (signed s h1 h2 sp lift fin) ht mixed noSquare

end SFC5
#print SFC5.CubicRows
#check SFC5.strong
#print axioms SFC5.signed
#print axioms SFC5.strong
