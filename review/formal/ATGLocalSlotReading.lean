import ATGLocalValueSet

/-! Coefficients in the actual varying quotients Hₖ,₂. The scalar
entry is lifted algebraically and both input coordinates may contain
a negative shift. The ring isomorphism preserves the chosen linear
generator exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet Period
variable {A C E K : Type} [CommRing A] [CommRing C] [Field E] [Field K]
    [NumberField K] {q : ℕ} {v : Val E} {p : Period A q v}

namespace Period
variable (p : Period A q v) (hf : Function.Bijective p.F)

def entry (k : ℕ) : A →+* p.slotRing hf k :=
  (Ideal.Quotient.mk (p.slotIdeal hf k)).comp (algebraMap A (Inverted A q))

def slotInput (k : ℕ) (d : ℚ) (a : A) :=
  p.entry hf k (p.num d)*Ring.inverse (p.entry hf k (p.den d))*p.entry hf k a

end Period

namespace Thick
variable (T : Thick p C) (hv : Eqv v (q:E) 1) (hf : Function.Bijective p.F)

def thetaSlot (k : ℕ) : p.slotRing hf k →+* E :=
  T.res.comp (T.slotIso hv hf k).toRingHom

theorem iso_entry (k : ℕ) (a : A) :
    T.slotIso hv hf k (p.entry hf k a)=T.emb k a :=
  T.iso_num hv hf k a

theorem evaluation (k : ℕ) (a : A) :
    T.thetaSlot hv hf k (p.entry hf k a)=p.θ (p.fr k a) := by
  change T.res (T.slotIso hv hf k (p.entry hf k a))=_
  rw [T.iso_entry,emb,RingHom.comp_apply,T.agree]

theorem iso_gen (k : ℕ) :
    T.slotIso hv hf k (p.entry hf k (p.divisor hf k))=T.ι p.ξ :=
  T.iso_ξ hv hf k

theorem iso_den (k : ℕ) (d : ℚ) :
    T.slotIso hv hf k (Ring.inverse (p.entry hf k (p.den d))) =
      Ring.inverse (T.emb k (p.den d)) := by
  have hu : IsUnit (p.entry hf k (p.den d)) := by
    have h := (T.den_unit d k).map (T.slotIso hv hf k).symm
    rwa [← T.iso_entry hv hf,RingEquiv.symm_apply_apply] at h
  apply (T.den_unit d k).mul_right_cancel
  rw [Ring.inverse_mul_cancel _ (T.den_unit d k),← T.iso_entry hv hf,
    ← map_mul,Ring.inverse_mul_cancel _ hu,map_one]

theorem iso_input (k : ℕ) (d : ℚ) (a : A) :
    T.slotIso hv hf k (p.slotInput hf k d a)=T.input d a k := by
  rw [slotInput,map_mul,map_mul,T.iso_den,T.iso_entry,T.iso_entry]
  rfl

def algebraicSlot (k : ℕ) (φ : K →+* E) : K →+* p.slotRing hf k :=
  (T.slotIso hv hf k).symm.toRingHom.comp (T.algebraic φ)

theorem iso_lift (k : ℕ) (φ : K →+* E) (y : K) :
    T.slotIso hv hf k (T.algebraicSlot hv hf k φ y)=T.algebraic φ y :=
  RingEquiv.apply_symm_apply _ _

theorem eval_lift (k : ℕ) (φ : K →+* E) (y : K) :
    T.thetaSlot hv hf k (T.algebraicSlot hv hf k φ y)=φ y := by
  change T.res (T.slotIso hv hf k (T.algebraicSlot hv hf k φ y))=φ y
  rw [T.iso_lift,T.res_algebraic]

theorem unique_slot (k : ℕ) (φ : K →+* E) (α : K →+* p.slotRing hf k)
    (h : ∀ y, T.thetaSlot hv hf k (α y)=φ y) :
    α=T.algebraicSlot hv hf k φ := by
  have he : (T.slotIso hv hf k).toRingHom.comp α=T.algebraic φ :=
    (T.unique_lift φ).unique h (T.res_algebraic φ)
  ext y
  apply (T.slotIso hv hf k).injective
  rw [T.iso_lift]
  exact DFunLike.congr_fun he y

def slotOutput (k : ℕ) (φ : K →+* E) (y : K) (u w : ℚ) (a b : A) :=
  p.slotInput hf k u a+T.algebraicSlot hv hf k φ y*p.slotInput hf k w b

theorem iso_output (k : ℕ) (φ : K →+* E) (y : K) (u w : ℚ) (a b : A) :
    T.slotIso hv hf k (T.slotOutput hv hf k φ y u w a b) =
      T.shifted (T.algebraic φ y) u w a b k := by
  rw [slotOutput,map_add,map_mul,T.iso_lift,T.iso_input,T.iso_input]
  rfl

end Thick
end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.Thick.evaluation
#print axioms FC.Fibre.ATG.Local.Thick.unique_slot
#print axioms FC.Fibre.ATG.Local.Thick.iso_output
