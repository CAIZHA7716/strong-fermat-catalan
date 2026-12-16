import SpectralPlaces
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-! Enumerate every complex embedding of a number field exactly once.
The index range and uniform weights are compatible with PlacesData.
No choice between members of a complex conjugate pair is made. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FC.Fibre.Spectral.Arch
open Jet
variable (K : Type) [Field K] [NumberField K]

def enumeration : Fin (Module.finrank ℚ K) ≃ (K →+* ℂ) :=
  (Fintype.equivFinOfCardEq (NumberField.Embeddings.card K ℂ)).symm

def embeddings := Finset.range (Module.finrank ℚ K)

def emb (n : ℕ) : K →+* ℂ :=
  enumeration K ⟨n % Module.finrank ℚ K,Nat.mod_lt _ Module.finrank_pos⟩

def weight (_ : ℕ) : ℝ := 1/(Module.finrank ℚ K:ℝ)

theorem emb_fin (i : Fin (Module.finrank ℚ K)) : emb K i.val = enumeration K i := by
  unfold emb
  apply congrArg (enumeration K)
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem complete (φ : K →+* ℂ) : ∃! n, n∈embeddings K ∧ emb K n=φ := by
  obtain ⟨i,hi⟩ := (enumeration K).surjective φ
  refine ⟨i.val,⟨Finset.mem_range.mpr i.isLt,(emb_fin K i).trans hi⟩,?_⟩
  rintro n ⟨hn,he⟩
  let k : Fin (Module.finrank ℚ K) := ⟨n,Finset.mem_range.mp hn⟩
  exact congrArg Fin.val ((enumeration K).injective
    (show enumeration K k=enumeration K i by rw [← emb_fin,hi];exact he))

theorem nonneg (n : ℕ) (_ : n∈embeddings K) : 0≤weight K n := by
  unfold weight;positivity

theorem mass : ∑ n∈embeddings K, weight K n=1 := by
  have h : 0<(Module.finrank ℚ K:ℝ) := by
    exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K))
  rw [embeddings]
  simp only [weight,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

theorem mean (f : (K →+* ℂ) → ℝ) :
    (∑ n∈embeddings K, weight K n*f (emb K n)) =
      (∑ φ : K →+* ℂ, f φ)/(Module.finrank ℚ K:ℝ) := by
  rw [embeddings,← Fin.sum_univ_eq_sum_range]
  simp_rw [emb_fin,weight]
  rw [← Finset.mul_sum,Equiv.sum_comp]
  ring

variable {K} {B N : ℕ} {I : Type} (p : Places B N) (v : ℕ → ℕ → Val K)
    (hv : ∀ q : ℕ, q.Prime → ∀ l∈p.above q, Normal (v q l) q)
    (hp : ∀ q : ℕ, q.Prime → ∀ l∈p.above q, 0≤p.weight q l)

def places : PlacesData K B N :=
  ⟨p,v,hv,hp,embeddings K,emb K,weight K,nonneg K,mass K⟩

theorem arch_eq (z w : K) (X : I → K) (i : I) :
    arch (places p v hv hp) z w X i =
      (∑ φ : K →+* ℂ, Infinity24.atEmb φ z w (X i))/(Module.finrank ℚ K:ℝ) :=
  mean K (fun φ => Infinity24.atEmb φ z w (X i))

theorem height_eq (z w : K) (X : I → K) (i : I) :
    height (places p v hv hp) z w X i =
      (∑ φ : K →+* ℂ, Infinity24.atEmb φ z w (X i))/(Module.finrank ℚ K:ℝ) -
        Tail.sumAll p (fun q l => bottom (v q l) z w (X i)) := by
  rw [height,arch_eq]
  rfl

end FC.Fibre.Spectral.Arch
#print axioms FC.Fibre.Spectral.Arch.complete
#print axioms FC.Fibre.Spectral.Arch.mass
#print axioms FC.Fibre.Spectral.Arch.mean
#print axioms FC.Fibre.Spectral.Arch.height_eq
