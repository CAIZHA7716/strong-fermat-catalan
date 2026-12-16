import ATGMarkFrameInput
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Choose a global element generating the different simultaneously at all places above q. Its norm has exactly the q-part of the absolute discriminant. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet NumberField Ideal

namespace Discriminant
variable {L : Type} [Field L] [NumberField L] {q e : ℕ}


open scoped nonZeroDivisors

theorem quotient_prime {I : Ideal (𝓞 L)} (hi : I≠⊥) (hq : q.Prime)
    (hc : IsCoprime I (Ideal.span {(q:𝓞 L)})) : ¬q∣I.absNorm := by
  rw [absNorm_eq_natCard]
  intro hq'
  let _ : Fact q.Prime := ⟨hq⟩
  have hne : Nat.card (𝓞 L ⧸ I)≠0 := by
    rw [←absNorm_eq_natCard]
    exact absNorm_ne_zero_of_nonZeroDivisors ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩
  have : Finite (𝓞 L ⧸ I) := Nat.finite_of_card_ne_zero hne
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' q hq'
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp
    (show (1:𝓞 L)∈I ⊔ Ideal.span {(q:𝓞 L)} from (isCoprime_iff_sup_eq.mp hc).symm ▸ Submodule.mem_top)
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hb
  let φ := Ideal.Quotient.mk I
  have ha' : φ a=0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have hc' : (q:𝓞 L ⧸ I)*φ c=1 := by
    rw [←map_natCast φ,←map_mul,←hc,←zero_add (φ b),←ha',←map_add,he,map_one]
  have hz := addOrderOf_nsmul_eq_zero x
  rw [hx,nsmul_eq_mul] at hz
  have hz' : x=0 := by
    calc x = 1*x := (one_mul x).symm
         _ = φ c*((q:𝓞 L ⧸ I)*x) := by rw [←mul_assoc,mul_comm (φ c),hc']
         _ = 0 := by rw [hz,mul_zero]
  rw [hz',addOrderOf_zero] at hx
  exact hq.ne_one hx.symm

structure LocalGenerator (L : Type) [Field L] [NumberField L] (q : ℕ) where
  a : 𝓞 L
  nz : a≠0
  J : Ideal (𝓞 L)
  nonzero : J≠⊥
  coprime : IsCoprime J (Ideal.span {(q:𝓞 L)})
  span : Ideal.span {a}=J*differentIdeal ℤ (𝓞 L)

def abs (L : Type) [Field L] [NumberField L] := (NumberField.discr L).natAbs
theorem abs_pos (L : Type) [Field L] [NumberField L] : 0<abs L :=
  Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)

theorem exists_generator (L : Type) [Field L] [NumberField L] (hq : q.Prime) :
    Nonempty (LocalGenerator L q) := by
  have hn : differentIdeal ℤ (𝓞 L)≠⊥ := by
    intro h
    have he := absNorm_differentIdeal L (𝓞 L)
    rw [h,absNorm_bot] at he
    exact (abs_pos L).ne he
  let D : (Ideal (𝓞 L))⁰ := ⟨_,mem_nonZeroDivisors_of_ne_zero hn⟩
  have hq' : Ideal.span {(q:𝓞 L)}≠⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast hq.ne_zero)
  obtain ⟨J,hJ,hc⟩ := ClassGroup.exists_mk0_eq_and_isCoprime (ClassGroup.mk0 D)⁻¹ hq'
  obtain ⟨a,ha,he⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp hJ
  exact ⟨⟨a,ha,J,nonZeroDivisors.coe_ne_zero J,hc,he.symm⟩⟩

theorem LocalGenerator.norm_order (g : LocalGenerator L q) (hq : q.Prime) :
    (Algebra.norm ℤ g.a).natAbs.factorization q=(abs L).factorization q := by
  rw [←absNorm_span_singleton,g.span,map_mul,absNorm_differentIdeal L (𝓞 L)]
  change (g.J.absNorm*abs L).factorization q=_
  rw [Nat.factorization_mul _ (abs_pos L).ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (quotient_prime g.nonzero hq g.coprime),zero_add]
  exact absNorm_ne_zero_of_nonZeroDivisors ⟨g.J,mem_nonZeroDivisors_of_ne_zero g.nonzero⟩

end Discriminant

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Discriminant.exists_generator
#print axioms FC.Fibre.ATG.H.Power.Discriminant.LocalGenerator.norm_order
