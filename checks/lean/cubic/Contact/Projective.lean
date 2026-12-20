import Recursion
import Mathlib.Algebra.Field.Basic

namespace SFC3.Contact
open Polynomial

variable {A k : Type*} [CommRing A] [Field k]
  {π : A →+* k} {f g : Plane A} {V : A[X]} {m : ℕ}
  {F G : A → A → A → A} {i j l x y z : A}

/-- Coordinates have already been put in the order used by shift.
    These two identities are the interface to the homogeneous input. -/
structure Chart (F : A → A → A → A) (f : Plane A) (i j l : A) (degree : ℕ) : Prop where
  scale : ∀ r x y z, F (r*x) (r*y) (r*z) = r^degree * F x y z
  shift : ∀ s t, F i (j+s) (l+t) = point f s t

variable {d e : ℕ}

theorem Chart.zero (h : Chart F f i j l d) {r : A} (hr : r*x = i)
    (he : F x y z = 0) : point f (r*y-j) (r*z-l) = 0 := by
  rw [← h.shift,add_sub_cancel,add_sub_cancel,← hr,h.scale,he,mul_zero]

theorem nonzero_pivot {a b c r s t : k} (ha : a ≠ 0)
    (hn : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) (hs : a*s = b*r) (ht : a*t = c*r) : r ≠ 0 := by
  intro h
  rw [h,mul_zero] at hs ht
  exact hn.elim (fun he => he h) (fun he => he.elim
    (fun h' => h' ((mul_eq_zero.mp hs).resolve_left ha))
    (fun h' => h' ((mul_eq_zero.mp ht).resolve_left ha)))

theorem residue_shift {r : A} (hx : π x ≠ 0) (hr : r*x = i)
    (h : π i*π y = π j*π x) : π (r*y-j) = 0 := by
  rw [map_sub,map_mul,sub_eq_zero]
  apply mul_right_cancel₀ hx
  rw [← h,← hr,map_mul]
  ring

variable [IsDomain A]

theorem projective_unique [IsLocalHom π] (c : Certificate π f g V m)
    (hF : Chart F f i j l d) (hG : Chart G g i j l e) (hi : π i ≠ 0)
    (hn : π x ≠ 0 ∨ π y ≠ 0 ∨ π z ≠ 0)
    (hy : π i*π y = π j*π x) (hz : π i*π z = π l*π x)
    (ef : F x y z = 0) (eg : G x y z = 0) :
    ∃ r : Aˣ, (r:A)*x = i ∧ (r:A)*y = j ∧ (r:A)*z = l := by
  have hx := nonzero_pivot hi hn hy hz
  obtain ⟨u,hu⟩ := IsUnit.of_map π i hi.isUnit
  obtain ⟨w,hw⟩ := IsUnit.of_map π x hx.isUnit
  let r := u*w⁻¹
  have hr : (r:A)*x = i := by
    rw [← hw,← hu]
    simp [r,mul_assoc]
  have he := (c.iff_origin (residue_shift hx hr hy) (residue_shift hx hr hz)).mp
    ⟨hF.zero hr ef,hG.zero hr eg⟩
  exact ⟨r,hr,sub_eq_zero.mp he.1,sub_eq_zero.mp he.2⟩

theorem through_residue {a b i j x y : k} (ha : a ≠ 0) (ho : i*b = j*a)
    (hv : x*b = y*a) : i*y = j*x := by
  apply mul_right_cancel₀ ha
  linear_combination x*ho - i*hv

/-- Both triples pass the minor tests against the same nonzero residue representative.
    The pivot need not be the coordinate used to enumerate that residue. -/
theorem section_unique [IsLocalHom π] {a b c : k}
    (steps : Steps f g m V) (hm : 0 < m) (hd : π (slope f) ≠ 0)
    (lead : π ((g.eval V).coeff m) ≠ 0)
    (hF : Chart F f i j l d) (hG : Chart G g i j l e) (hi : π i ≠ 0)
    (hv : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (ho : π i*b = π j*a) (ho' : π i*c = π l*a)
    (hn : π x ≠ 0 ∨ π y ≠ 0 ∨ π z ≠ 0)
    (hy : π x*b = π y*a) (hz : π x*c = π z*a)
    (ef : F x y z = 0) (eg : G x y z = 0) :
    ∃ r : Aˣ, (r:A)*x = i ∧ (r:A)*y = j ∧ (r:A)*z = l := by
  have ha := nonzero_pivot hi hv ho ho'
  exact projective_unique (steps.certify hm hd lead) hF hG hi hn
    (through_residue ha ho hy) (through_residue ha ho' hz) ef eg

end SFC3.Contact
