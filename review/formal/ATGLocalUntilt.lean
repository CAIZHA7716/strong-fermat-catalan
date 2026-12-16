import ATGLocalRoots

/-! Pass from actual compatible root systems to the pretilt. This
uses the multiplicative equivalence with the perfection modulo q. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.ATG.Local.Cp
open Perfection
variable {q : ℕ} [Fact q.Prime]

abbrev Flat (q : ℕ) [Fact q.Prime] := PreTilt (O q) q

scoped instance flatDomain : IsDomain (Flat q) := pretilt_domain

def rootsEquiv (q : ℕ) [Fact q.Prime] : Perfection (O q) q ≃* Flat q :=
  Perfection.quotientMulEquiv q (I q)

theorem base (x : Flat q) : component 0 ((rootsEquiv q).symm x)=PreTilt.untilt x :=
  coeff_zero_symm_quotientMulEquiv (I:=I q) x

theorem onto (a : O q) : ∃ x : Flat q, PreTilt.untilt x=a := by
  obtain ⟨f,hf⟩ := root_system a
  exact ⟨rootsEquiv q f,by rw [← base,MulEquiv.symm_apply_apply,hf]⟩

theorem flat_division {x y : Flat q} (h : PreTilt.untilt x ∣ PreTilt.untilt y) :
    x ∣ y := by
  rw [← base,← base y] at h
  have ht := map_dvd (rootsEquiv q) (systems_dvd h)
  rwa [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply] at ht

abbrev Inf (q : ℕ) [Fact q.Prime] := WittVector q (Flat q)

def chooseTilt (a : O q) := Classical.choose (onto a)

theorem tilt_spec (a : O q) : PreTilt.untilt (chooseTilt a)=a :=
  Classical.choose_spec (onto a)

def principalTilt (q : ℕ) [Fact q.Prime] := chooseTilt (q:O q)

theorem div_principal {x : Flat q} (h : PreTilt.coeff 0 x=0) :
    principalTilt q ∣ x := by
  apply flat_division
  rw [principalTilt,tilt_spec,← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem,
    PreTilt.mk_untilt_eq_coeff_zero,h]

end FC.Fibre.ATG.Local.Cp
#print axioms FC.Fibre.ATG.Local.Cp.onto
#print axioms FC.Fibre.ATG.Local.Cp.flat_division
#print axioms FC.Fibre.ATG.Local.Cp.div_principal
