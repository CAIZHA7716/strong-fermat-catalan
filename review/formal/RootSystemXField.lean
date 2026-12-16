import GaloisHull

/-! A common finite rational splitting field containing a given finite
family of complex algebraic numbers. The prescribed complex values
are preserved, including any simultaneous choices of radical signs. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Fibre.Radicals
open Polynomial

variable {I : Type} [Fintype I] (x : I → ℂ)

def poly := ∏ i, minpoly ℚ (x i)
def field : Subfield ℂ := (hull (poly x)).toSubfield

instance nf : NumberField (field x) := hull.nf _
instance normal : IsGalois ℚ (field x) := hull.normal _

theorem nonzero (h : ∀ i, IsIntegral ℚ (x i)) : poly x≠0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => minpoly.ne_zero (h i))

theorem member (h : ∀ i, IsIntegral ℚ (x i)) (i : I) : x i∈field x := by
  apply hull.mem _ (nonzero x h)
  rw [poly,map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval ℚ (x i))

def lift (h : ∀ i, IsIntegral ℚ (x i)) (i : I) : field x := ⟨x i,member x h i⟩

def anchor : field x →+* ℂ := (field x).subtype

theorem value (h : ∀ i, IsIntegral ℚ (x i)) (i : I) :
    anchor x (lift x h i)=x i := rfl

theorem div {a b : ℂ} (ha : IsIntegral ℚ a) (hb : IsIntegral ℚ b) :
    IsIntegral ℚ (a/b) := by rw [div_eq_mul_inv];exact ha.mul hb.inv

theorem square {x : ℂ} (h : x^2= -1) : IsIntegral ℚ x := by
  apply IsIntegral.of_pow (by decide : 0<2)
  rw [h]
  exact isIntegral_one.neg

theorem zeta {x : ℂ} (h : x^2+x+1=0) : IsIntegral ℚ x := by
  apply IsIntegral.of_pow (by decide : 0<3)
  rw [show x^3=1 by linear_combination (x-1)*h]
  exact isIntegral_one

end FC.Fibre.Radicals
#print axioms FC.Fibre.Radicals.normal
#print axioms FC.Fibre.Radicals.member
