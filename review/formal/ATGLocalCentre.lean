import ATGLocalConstruct
import ATGLocalWittPeriod
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.FieldTheory.Galois.Basic

/-! Choose an embedding inducing a given prime of the number field.
Over a Galois field the conjugates of one embedding suffice. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace FC.Fibre.ATG.Local.Cp
open NumberField Spectral
open scoped Pointwise
variable {K : Type} [Field K] [NumberField K] {q : ℕ} [hq : Fact q.Prime]

omit [NumberField K] in
theorem norm_int (φ : K →+* ℂ_[q]) (a : 𝓞 K) : ‖φ (a:K)‖≤1 := by
  let : Algebra ℤ ℂ_[q] := Ring.toIntAlgebra _
  have h : IsIntegral ℤ (φ (a:K)) := IsIntegral.map φ.toIntAlgHom a.2
  have ht : IsIntegral (O q) (φ (a:K)) := h.tower_top
  rw [norm_val,← NNReal.coe_one,NNReal.coe_le_coe]
  exact (PadicComplexInt.integers q).isIntegral_iff_v_le_one.mp ht

def centre (φ : K →+* ℂ_[q]) : Ideal (𝓞 K) where
  carrier := {a | ‖φ (a:K)‖<1}
  zero_mem' := by change ‖φ (0:K)‖<1; rw [map_zero,norm_zero]; exact zero_lt_one
  add_mem' := by
    intro x y hx hy
    change ‖φ ((x:K)+y)‖<1
    rw [map_add]
    exact (PadicComplex.isNonarchimedean q _ _).trans_lt (max_lt hx hy)
  smul_mem' := by
    intro x y hy
    change ‖φ ((x:K)*y)‖<1
    rw [map_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_int φ x)).trans_lt hy

theorem centre_prime (φ : K →+* ℂ_[q]) : (centre φ).IsPrime := by
  constructor
  · intro h
    have hn : (1:𝓞 K)∈centre φ := by rw [h]; trivial
    change ‖φ (1:K)‖<1 at hn
    rw [map_one,norm_one] at hn
    exact lt_irrefl _ hn
  intro x y h
  change ‖φ ((x:K)*y)‖<1 at h
  rw [map_mul,norm_mul] at h
  change ‖φ (x:K)‖<1 ∨ ‖φ (y:K)‖<1
  by_contra! he
  exact h.not_ge (one_le_mul_of_one_le_of_one_le he.1 he.2)

abbrev baseI (q : ℕ) [hq : Fact q.Prime] := (Finite.base ⟨q,hq.out⟩).asIdeal

theorem centre_over (φ : K →+* ℂ_[q]) : (centre φ).LiesOver (baseI q) := by
  have h : (baseI q).IsMaximal := (Finite.base ⟨q,hq.out⟩).isMaximal
  rw [Ideal.liesOver_iff,Ideal.under_def]
  apply h.eq_of_le (Ideal.comap_ne_top _ (centre_prime φ).ne_top)
  change Ideal.span {(q:ℤ)}≤_
  rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap]
  change ‖φ ((algebraMap ℤ (𝓞 K) (q:ℤ)):K)‖<1
  rw [map_natCast]
  change ‖φ (q:K)‖<1
  rw [map_natCast]
  exact norm_q_lt

theorem galois [IsGalois ℚ K] (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (baseI q)] :
    ∃ φ : K →+* ℂ_[q], centre φ=P := by
  let φ := (IsAlgClosed.lift (R:=ℚ) (S:=K) (M:=ℂ_[q])).toRingHom
  have : (centre φ).IsPrime := centre_prime φ
  have : (centre φ).LiesOver (baseI q) := centre_over φ
  obtain ⟨σ,hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (baseI q) P (centre φ) Gal(K/ℚ)
  refine ⟨φ.comp σ.toRingHom,?_⟩
  ext a
  change σ • a ∈ centre φ ↔ a∈P
  rw [← hσ,Ideal.smul_mem_pointwise_smul_iff]

end FC.Fibre.ATG.Local.Cp
#print axioms FC.Fibre.ATG.Local.Cp.norm_int
#print axioms FC.Fibre.ATG.Local.Cp.centre_over
#print axioms FC.Fibre.ATG.Local.Cp.galois
