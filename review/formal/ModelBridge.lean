import ArchModel
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Construct an actual root and fix the sign of the rational parameter
before the single-mark comparisons. Both signs of B/C are needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Fibre
open Real Mark Local12 Local12.Plan Refined

def Ratio12 (A B C : ℕ) (j : ℚ) := |j| = (B:ℚ)/C ∧ |j+1|=(A:ℚ)/C

theorem choose12 {A B C : ℕ} (hp : Primitive A B C) : ∃ j, Ratio12 A B C j := by
  have hc : (0:ℚ)<C := by exact_mod_cast hp.2.2.1
  have ha : (0:ℚ)<A := by exact_mod_cast hp.1
  have hb : (0:ℚ)<B := by exact_mod_cast hp.2.1
  rcases hp.2.2.2.2.2.2 with h|h|h
  · have h' : (A:ℚ)+B=C := by exact_mod_cast h
    refine ⟨-((B:ℚ)/C),by rw [abs_neg,abs_of_pos (div_pos hb hc)],?_⟩
    rw [show -((B:ℚ)/C)+1=(A:ℚ)/C by field_simp;linarith,abs_of_pos (div_pos ha hc)]
  · have h' : (A:ℚ)+C=B := by exact_mod_cast h
    refine ⟨-((B:ℚ)/C),by rw [abs_neg,abs_of_pos (div_pos hb hc)],?_⟩
    rw [show -((B:ℚ)/C)+1= -((A:ℚ)/C) by field_simp;linarith,
      abs_neg,abs_of_pos (div_pos ha hc)]
  · have h' : (B:ℚ)+C=A := by exact_mod_cast h
    refine ⟨(B:ℚ)/C,abs_of_pos (div_pos hb hc),?_⟩
    rw [show (B:ℚ)/C+1=(A:ℚ)/C by field_simp;linarith,abs_of_pos (div_pos ha hc)]

theorem root12 (j : ℂ) : ∃ U, fiber12 U j := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (j+1) (by decide : 0 < 2)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq j (by decide : 0 < 2)
  obtain ⟨U,hU⟩ := IsAlgClosed.exists_pow_nat_eq (s+t) (by decide : 0 < 3)
  refine ⟨U,?_⟩
  have h : U^6-1=2*t*U^3 := by
    rw [show U^6=(U^3)^2 by ring,hU]
    linear_combination hs-ht
  unfold fiber12
  rw [h,← ht]
  ring

theorem model12 {A B C : ℕ} {j : ℚ} {U : ℂ} (hp : Primitive A B C)
    (h : Ratio12 A B C j) (hf : fiber12 U j) : Model12 A B C U j := by
  have hc : (0:ℝ)<C := by exact_mod_cast hp.2.2.1
  have h₁ : |(j:ℝ)|=(B:ℝ)/C := by
    simpa only [Rat.cast_abs,Rat.cast_div,Rat.cast_natCast] using
      congrArg (fun x : ℚ => (x:ℝ)) h.1
  have h₂ : |((j+1:ℚ):ℝ)|=(A:ℝ)/C := by
    simpa only [Rat.cast_abs,Rat.cast_div,Rat.cast_natCast] using
      congrArg (fun x : ℚ => (x:ℝ)) h.2
  refine ⟨hf,?_,?_⟩
  · rw [Complex.norm_ratCast,h₁,div_mul_cancel₀ _ hc.ne']
  · rw [← Rat.cast_one (α:=ℂ),← Rat.cast_add,Complex.norm_ratCast,h₂,div_mul_cancel₀ _ hc.ne']

def OuterPQ : Prop := ∀ (p : Plan) (x B C : ℕ), Primitive (x^2) B C →
    Orders (start p) B → Orders 5 C → (p=dyadic → Orders 7 C) →
    eligible p (B.factorization 2) → ∀ (j : ℚ) (U : ℂ), Ratio12 (x^2) B C j →
    fiber12 U j → (∀ (ζ V : ℂ), standard ζ → fiber12 V j → ¬RationalPoint ζ V) →
    Realized B C (outer12 C U) (Fees.fee (prof p)) (fun q b c => pairPay 6 (PQ.ask p q b c))

theorem sourcesPQ (o : OuterPQ) : SourcesPQ := by
  intro p x B C hp hb hc hd he hn
  obtain ⟨j,hj⟩ := choose12 hp
  obtain ⟨U,hU⟩ := root12 j
  obtain ⟨z,hz,eq⟩ := surface12 hp (model12 hp hj hU)
  have h := o p x B C hp hb hc hd he j U hj hU (fun ζ V hζ hv => hn ζ V j hζ hv hj.1)
  rw [eq] at h
  exact PQ.toD12 hb he ⟨z,hz,h⟩

end FC.Fibre
#print axioms FC.Fibre.choose12
#print axioms FC.Fibre.root12
#print axioms FC.Fibre.sourcesPQ
