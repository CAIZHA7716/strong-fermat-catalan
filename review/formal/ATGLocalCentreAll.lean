import ATGLocalCentre

/-! Pass to the normal closure and descend the selected prime.
The chosen larger field will not appear in the application. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace FC.Fibre.ATG.Local.Cp
open NumberField IntermediateField
variable {K : Type} [Field K] [NumberField K] {q : ℕ} [hq : Fact q.Prime]

theorem descend (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois ℚ L]
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (baseI q)] :
    ∃ φ : K →+* ℂ_[q], centre φ=P := by
  obtain ⟨Q,hQ,hP⟩ :=
    P.exists_ideal_over_prime_of_isIntegral_of_isDomain (S:=𝓞 L)
      (by rw [RingOfIntegers.ker_algebraMap_eq_bot]; exact bot_le)
  have : Q.LiesOver P := (Ideal.liesOver_iff Q P).mpr hP.symm
  have : Q.LiesOver (baseI q) := Ideal.LiesOver.trans Q P _
  obtain ⟨ψ,hψ⟩ := galois (q:=q) Q
  refine ⟨ψ.comp (algebraMap K L),?_⟩
  rw [← hP,← hψ]
  rfl

theorem select (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (baseI q)] :
    ∃ φ : K →+* ℂ_[q], centre φ=P := by
  let F := AlgebraicClosure ℚ
  let φ := IsAlgClosed.lift (R:=ℚ) (S:=K) (M:=F)
  let : Algebra K F := φ.toAlgebra
  have : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  let L := normalClosure ℚ K F
  have : NumberField L := NumberField.of_module_finite ℚ L
  exact descend L P

end FC.Fibre.ATG.Local.Cp
#print axioms FC.Fibre.ATG.Local.Cp.select
