import ATGLocalH2Cover

/-! The shifted quotient Hₖ,₂ is identified with the common
thickening by applying the kth power of Frobenius to numerators.
The generator ξₖ maps to ξ, fixing the normalization of layer one. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet Period
variable {A C E : Type} [CommRing A] [CommRing C] [Field E] {q : ℕ}
    {v : Val E} {p : Period A q v}

abbrev Period.slotIdeal (p : Period A q v) (hf : Function.Bijective p.F) (k : ℕ) :=
  Ideal.span {(algebraMap A (Inverted A q) (p.divisor hf k))^2}

abbrev Period.slotRing (p : Period A q v) (hf : Function.Bijective p.F) (k : ℕ) :=
  Inverted A q ⧸ p.slotIdeal hf k

namespace Thick
variable (T : Thick p C) (hv : Eqv v (q:E) 1) (hf : Function.Bijective p.F)

def slotMap (k : ℕ) : Inverted A q →+* C :=
  IsLocalization.Away.lift (q:A) (g:=T.ι.comp (p.fr k)) (T.unit (by
    rw [RingHom.comp_apply,T.agree,map_natCast,map_natCast]
    exact hv.ne))

theorem numerator (k : ℕ) (a : A) :
    T.slotMap hv k (algebraMap A (Inverted A q) a)=T.ι (p.fr k a) := by
  rw [slotMap,IsLocalization.Away.lift_eq]
  rfl

include hf in
theorem slot_surj (k : ℕ) : Function.Surjective (T.slotMap hv k) := by
  intro x
  obtain ⟨n,a,ha⟩ := T.clear hv x
  obtain ⟨b,rfl⟩ := (p.fr_bijective hf k).surjective a
  let s : Inverted A q := IsLocalization.Away.invSelf (q:A)
  have hi : s*algebraMap A (Inverted A q) (q:A)=1 := by
    rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _
  have he := congrArg (T.slotMap hv k) hi
  rw [map_mul,T.numerator,map_natCast,map_natCast,map_one] at he
  refine ⟨algebraMap A (Inverted A q) b*s^n,?_⟩
  rw [map_mul,T.numerator,map_pow,← ha,mul_assoc,← mul_pow,mul_comm (q:C),he,one_pow,mul_one]

theorem numerator_zero (k : ℕ) (a : A) :
    T.ι (p.fr k a)=0 ↔ (p.divisor hf k)^2 ∣ a := by
  rw [T.kernel]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨d,rfl⟩ := (p.fr_bijective hf k).surjective c
    exact ⟨d,(p.fr_bijective hf k).injective (by rw [map_mul,map_pow,p.image_divisor,hc])⟩
  rintro ⟨b,rfl⟩
  rw [map_mul,map_pow,p.image_divisor]
  exact dvd_mul_right _ _

theorem slot_ker (k : ℕ) : RingHom.ker (T.slotMap hv k)=p.slotIdeal hf k := by
  ext z
  rw [RingHom.mem_ker,slotIdeal,Ideal.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (q:A) z
    have he := congrArg (T.slotMap hv k) ha
    rw [map_mul,h,zero_mul,T.numerator] at he
    have hd := map_dvd (algebraMap A (Inverted A q)) ((T.numerator_zero hf k a).mp he.symm)
    rw [map_pow,← ha] at hd
    have hi := dvd_mul_of_dvd_left hd ((IsLocalization.Away.invSelf (q:A):Inverted A q)^n)
    rw [mul_assoc,← mul_pow,IsLocalization.Away.mul_invSelf,one_pow,mul_one] at hi
    exact hi
  rintro ⟨b,rfl⟩
  rw [map_mul,← map_pow (algebraMap A (Inverted A q)),T.numerator,
    (T.numerator_zero hf k _).mpr dvd_rfl,zero_mul]

def slotIso (k : ℕ) : p.slotRing hf k ≃+* C :=
  (Ideal.quotEquivOfEq (T.slot_ker hv hf k).symm).trans
    (RingHom.quotientKerEquivOfSurjective (T.slot_surj hv hf k))

theorem iso_mk (k : ℕ) (z : Inverted A q) :
    T.slotIso hv hf k (Ideal.Quotient.mk (p.slotIdeal hf k) z)=T.slotMap hv k z := by
  rw [slotIso,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk]
  rfl

theorem iso_num (k : ℕ) (a : A) :
    T.slotIso hv hf k (Ideal.Quotient.mk (p.slotIdeal hf k)
      (algebraMap A (Inverted A q) a))=T.ι (p.fr k a) := by
  rw [T.iso_mk,T.numerator]

theorem iso_ξ (k : ℕ) :
    T.slotIso hv hf k (Ideal.Quotient.mk (p.slotIdeal hf k)
      (algebraMap A (Inverted A q) (p.divisor hf k)))=T.ι p.ξ := by
  rw [T.iso_num,p.image_divisor]

end Thick
end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.Thick.slotIso
#print axioms FC.Fibre.ATG.Local.Thick.iso_ξ
