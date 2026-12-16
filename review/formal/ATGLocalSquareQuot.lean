import ATGLocalSquare

/-! Reduce the ordinary principal kernel modulo the square of its
generator. Regularity is used once, for cancellation in the domain. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace FC.Fibre.ATG.Local.Thick
open Jet
variable {A B E : Type} [CommRing A] [CommRing B] [IsDomain B] [Field E]
    {q : ℕ} {v : Val E} {p : Period A q v}

def ofDomain (ι : A →+* B) (π : B →+* E) (hne : ι p.ξ≠0)
    (ha : ∀ z, π (ι z)=p.θ z) (hs : Function.Surjective π)
    (hk : ∀ z, π z=0 ↔ ι p.ξ ∣ z) :
    Thick p (B ⧸ Ideal.span {(ι p.ξ)^2}) := by
  let I := Ideal.span {(ι p.ξ)^2}
  let m := Ideal.Quotient.mk I
  have h₀ : ∀ z∈I, π z=0 := by
    intro z hz
    exact (hk z).mpr (dvd_trans (dvd_pow_self _ (by decide : (2:ℕ)≠0))
      (Ideal.mem_span_singleton.mp hz))
  let e := Ideal.Quotient.lift I π h₀
  have he (x : B) : e (m x)=π x := Ideal.Quotient.lift_mk _ _ _
  refine ⟨m.comp ι,e,fun z => (he _).trans (ha _),?_,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨m x,he _⟩
  · intro z
    constructor
    · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
      intro hz
      exact map_dvd m ((hk x).mp ((he _).symm.trans hz))
    rintro ⟨x,rfl⟩
    rw [RingHom.comp_apply,map_mul,he,ha,p.zero,zero_mul]
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  change m (ι p.ξ)*m x=0 ↔ e (m x)=0
  rw [he,hk,← map_mul]
  change Ideal.Quotient.mk I (ι p.ξ*x)=0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change ι p.ξ*x∈Ideal.span {(ι p.ξ)^2} ↔ _
  rw [Ideal.mem_span_singleton,sq,mul_dvd_mul_iff_left hne]

end FC.Fibre.ATG.Local.Thick
#print axioms FC.Fibre.ATG.Local.Thick.ofDomain
