import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- First eliminate a, then remove a common root of two quadratics.
   These identities work over any commutative ring. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace SFC5.Elim
variable {R : Type} [CommRing R]

def f0 (z b : R) : R :=
  let l := b-2*z*z
  let n := z*b*b-1
  2*(-b^3+4*z)*l*l - 4*b*z*n*l+n*n

theorem plain {a b e z : R} (hB : 2*a*b+4*z+2*e^2=0)
    (hC : 2*a+b^2+4*e*z=0) (hE : 2*a*z+2*b*e+1=0) : f0 z b=0 := by
  have h : z*b*b-1=2*(b-2*z*z)*e := by linear_combination z*hC-hE
  unfold f0
  dsimp only
  rw [h]
  linear_combination 2*(b-2*z*z)^2*(hB-b*hC)

def resultant (A B C D E F : R) :=
  (A*F-C*D)^2-(A*E-B*D)*(B*F-C*E)

theorem common {A B C D E F e : R} (h : A*e^2+B*e+C=0) (k : D*e^2+E*e+F=0) :
    resultant A B C D E F=0 := by
  have hc : C = -(A*e^2+B*e) := by linear_combination h
  have hf : F = -(D*e^2+E*e) := by linear_combination k
  rw [hc,hf]
  unfold resultant
  ring

def M (u v r e : R) :=
  2*e^2+(-8*r+4*u-8*v)*e+(6*r*r-8*r*u+12*r*v+2*u*u-4*u*v+4*v*v)
def N (u v r e : R) :=
  4*e^2+(-12*r+4*u-4*v)*e+(17*r*r-12*r*u+4*r*v+2*u*u)
def P (u v r e : R) :=
  -2*e^2+(10*r-4*u+4*v)*e+(-8*r*r+6*r*u-12*r*v-u*u+4*u*v)

def model (a u v r e : R) : Prop :=
  2*a*r+M u v r e=0 ∧ 2*a*(u-2*r)+N u v r e=0 ∧ 2*a*v+P u v r e=0

theorem scale {a b d e g : R}
    (hB : -(2*a*b+4*d*g+2*e^2)+2*(2*a*g+2*b*e+d^2)+2*(2*a*e+2*b*d+2*g^2)=0)
    (hC : -(2*a*d+b^2+4*e*g)+(a^2+4*b*g+4*d*e)+2*(2*a*g+2*b*e+d^2)=0)
    (hE : -(2*a*g+2*b*e+d^2)+(2*a*d+b^2+4*e*g)+(2*a*b+4*d*g+2*e^2)=0) (w : R) :
    model (a*w) ((2*a+3*b+d)*w) ((e+g)*w) ((a+b)*w) (e*w) := by
  unfold model M N P
  refine ⟨?_,?_,?_⟩
  · linear_combination w^2*hB
  · linear_combination w^2*hC
  · linear_combination w^2*hE

def f1 (u r : R) : R :=
  resultant (2+2*r)
    ((-8*r+4*u-8)-r*(10*r-4*u+4))
    ((6*r*r-8*r*u+12*r+2*u*u-4*u+4)-r*(-8*r*r+6*r*u-12*r-u*u+4*u))
    (4+2*(u-2*r))
    ((-12*r+4*u-4)-(u-2*r)*(10*r-4*u+4))
    ((17*r*r-12*r*u+4*r+2*u*u)-(u-2*r)*(-8*r*r+6*r*u-12*r-u*u+4*u))

def fInf (r : R) : R :=
  resultant (-2) (10*r-4) (-8*r*r+6*r-1)
    ((1-2*r)*2-r*4)
    ((1-2*r)*(-8*r+4)-r*(-12*r+4))
    ((1-2*r)*(6*r*r-8*r+2)-r*(17*r*r-12*r+2))

theorem finite_chart {a u r e : R} (h : model a u 1 r e) (h9 : (9:R) ≠ 0) :
    f1 u r=0 ∧ ¬(u+4=0 ∧ r+1=0) := by
  obtain ⟨h1,h2,h4⟩ := h
  unfold M at h1
  unfold N at h2
  unfold P at h4
  constructor
  · unfold f1
    apply common (e:=e)
    · linear_combination h1-r*h4
    · linear_combination h2-(u-2*r)*h4
  · rintro ⟨hu,hr⟩
    have hv : u= -4 := by linear_combination hu
    have hw : r= -1 := by linear_combination hr
    subst u r
    apply h9
    linear_combination 2*h1+h2+4*h4

theorem infinity {a r e : R} (h : model a 1 0 r e) : fInf r=0 := by
  obtain ⟨h1,h2,h4⟩ := h
  unfold M at h1
  unfold N at h2
  unfold P at h4
  unfold fInf
  apply common (e:=e)
  · linear_combination h4
  · linear_combination (1-2*r)*h1-r*h2

end SFC5.Elim
#print axioms SFC5.Elim.plain
#print axioms SFC5.Elim.scale
#print axioms SFC5.Elim.finite_chart
#print axioms SFC5.Elim.infinity
