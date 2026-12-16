import ATGLocalSlotReading

/-! At slot k divide the actual output by ξₖ^j and evaluate the
quotient. Earlier single slots impose a residue condition. Earlier
double slots impose exact vanishing in the square quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.ATG.Local.Thick
open Jet FC.Positive Period
variable {A C E K : Type} [CommRing A] [CommRing C] [Field E] [Field K]
    [NumberField K] {q : ℕ} {v : Val E} {p : Period A q v}
    (T : Thick p C) (hv : Eqv v (q:E) 1) (hf : Function.Bijective p.F)

def slotCut (k n : ℕ) (X : p.slotRing hf k) :=
  T.thetaSlot hv hf k X=0 ∧ (n=2 → X=0)

def slotLayer (k j : ℕ) (X : p.slotRing hf k) (m : ℝ) :=
  ∃ z : p.slotRing hf k, X=(p.entry hf k (p.divisor hf k))^j*z ∧
    Eqv v (T.thetaSlot hv hf k z) m

def slotValues (φ : K →+* E) (y : K) (M : Pattern) (k j : ℕ) (u w : ℚ) : Set ℝ :=
  {m | ∃ a b,
    (∀ i, i<k → 0<arity M i →
      T.slotCut hv hf i (arity M i) (T.slotOutput hv hf i φ y u w a b)) ∧
    T.slotLayer hv hf k j (T.slotOutput hv hf k φ y u w a b) m}

theorem cut_iff (k n : ℕ) (X : p.slotRing hf k) :
    T.slotCut hv hf k n X ↔ T.cut (T.slotIso hv hf k X) n := by
  have h : T.slotIso hv hf k X=0 ↔ X=0 := by
    rw [← map_zero (T.slotIso hv hf k),(T.slotIso hv hf k).injective.eq_iff]
  rw [slotCut,cut,h]
  rfl

theorem layer_iff (k j : ℕ) (X : p.slotRing hf k) (m : ℝ) :
    T.slotLayer hv hf k j X m ↔
    ∃ x, T.read (T.slotIso hv hf k X) j x ∧ Eqv v x m := by
  constructor
  · rintro ⟨z,hz,he⟩
    exact ⟨_,⟨T.slotIso hv hf k z,by rw [hz,map_mul,map_pow,T.iso_gen],rfl⟩,he⟩
  rintro ⟨x,⟨z,hz,rfl⟩,he⟩
  obtain ⟨w,rfl⟩ := (T.slotIso hv hf k).surjective z
  exact ⟨w,(T.slotIso hv hf k).injective (by rw [map_mul,map_pow,T.iso_gen,hz]),he⟩

theorem slot_values_eq (φ : K →+* E) (y : K) (M : Pattern) (k j : ℕ) (u w : ℚ) :
    T.slotValues hv hf φ y M k j u w = T.rawValues (T.algebraic φ y) M k j u w := by
  ext m
  simp only [slotValues,rawValues,Set.mem_ofPred_eq,eligible,T.cut_iff,T.layer_iff,T.iso_output]

variable {T} {φ : K →+* E} {y : K} {r : Chart p} {t : Template q}

theorem slot_least (he : T.algebraic φ y=T.ι r.s+T.eps r.D) (ht : r.Represents t)
    (M : Pattern) (hm : M∈patterns) (k : ℕ) (hk : k≤2) (j : ℕ)
    (hj : j<arity M k) (u w : ℚ) :
    IsLeast (T.slotValues hv hf φ y M k j u w) (t.pivot M k j u w) := by
  rw [T.slot_values_eq]
  exact raw_least he ht M hm k hk j hj u w

end FC.Fibre.ATG.Local.Thick
#print axioms FC.Fibre.ATG.Local.Thick.slot_values_eq
#print axioms FC.Fibre.ATG.Local.Thick.slot_least
