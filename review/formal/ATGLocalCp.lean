import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Domain

/-! We work with the completed algebraic closure of ℚ_q and its
actual valuation ring. The norm and the valuation of mathlib are
identified explicitly, including at q. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.ATG.Local.Cp
open scoped NNReal
variable {q : ℕ} [hq : Fact q.Prime]

abbrev O (q : ℕ) [Fact q.Prime] := ↥𝓞_ℂ_[q]

def incl (q : ℕ) [Fact q.Prime] := algebraMap (O q) ℂ_[q]

theorem inj : Function.Injective (incl q) := (PadicComplexInt.integers q).hom_inj

theorem norm_val (x : ℂ_[q]) : ‖x‖=((Valued.v x:ℝ≥0):ℝ) := by
  rw [PadicComplex.norm_eq_norm,Valued.v.norm_def]
  exact congrArg (fun a : ℝ≥0 => (a:ℝ)) (Valuation.embedding_restrict (PadicComplex.valued q).v x)

theorem le_one (x : O q) : ‖incl q x‖≤1 := by
  rw [norm_val,← NNReal.coe_one,NNReal.coe_le_coe]
  exact (PadicComplexInt.integers q).map_le_one x

theorem int_of_le {x : ℂ_[q]} (hx : ‖x‖≤1) : ∃ z, incl q z=x := by
  rw [norm_val,← NNReal.coe_one,NNReal.coe_le_coe] at hx
  exact (PadicComplexInt.integers q).exists_of_le_one hx

theorem dvd_iff {x y : O q} : x ∣ y ↔ ‖incl q y‖≤‖incl q x‖ := by
  rw [norm_val,norm_val,NNReal.coe_le_coe]
  exact (PadicComplexInt.integers q).le_iff_dvd.symm

theorem norm_q : ‖(q:ℂ_[q])‖=1/(q:ℝ) := by
  rw [norm_val,PadicComplex.valuation_p]
  simp

theorem q_gt : 1<(q:ℝ) := by exact_mod_cast hq.out.one_lt

theorem norm_q_lt : ‖(q:ℂ_[q])‖<1 := by
  rw [norm_q]
  rw [div_lt_iff₀ (zero_lt_one.trans (q_gt (q:=q))),one_mul]
  exact q_gt

theorem nonunit : ¬IsUnit (q:O q) := by
  intro h
  have he := dvd_iff.mp (show (q:O q) ∣ 1 from h.dvd)
  rw [map_one,norm_one,map_natCast] at he
  exact norm_q_lt.not_ge he

scoped instance not_unit : Fact (¬IsUnit (q:O q)) := ⟨nonunit⟩

theorem pretilt_domain : IsDomain (PreTilt (O q) q) :=
  PreTilt.isDomain ℂ_[q] (PadicComplex.valued q).v (O q) (PadicComplexInt.integers q) q

abbrev I (q : ℕ) [Fact q.Prime] := Ideal.span {(q:O q)}

theorem close_iff {x y : O q} {n : ℕ} :
    x ≡ y [SMOD (I q)^n • (⊤ : Ideal (O q))] ↔
      dist (incl q x) (incl q y) ≤ ‖(q:ℂ_[q])‖^n := by
  rw [smul_eq_mul,Ideal.mul_top,SModEq.sub_mem,I,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,dvd_iff,map_sub,map_pow,map_natCast,norm_pow,dist_eq_norm]

end FC.Fibre.ATG.Local.Cp
#print axioms FC.Fibre.ATG.Local.Cp.pretilt_domain
#print axioms FC.Fibre.ATG.Local.Cp.close_iff
