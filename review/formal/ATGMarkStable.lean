import ATGMarkGlobal
import Mathlib.FieldTheory.Galois.Basic

/-! Stability in H with the mass on a mark averaged over every
Galois automorphism. A nonrational mark has a translate disjoint
from each fiber; no orbit-count or degree hypothesis is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.ATG.H
open Jet Spectral FeeBridge
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X Y U V : K} {P : Gain.Profile}

omit [NumberField K] in
theorem same_direction {A B C D : K} (hu : U≠0 ∨ V≠0)
    (h : A*V=B*U) (k : C*V=D*U) : A*D=B*C := by
  rcases hu with hu|hv
  · apply mul_right_cancel₀ hu
    linear_combination C*h - A*k
  apply mul_right_cancel₀ hv
  linear_combination D*h - B*k

theorem moved [IsGalois ℚ K] (hn : nonrational X Y) :
    ∃ τ : Gal(K/ℚ), X*τ Y≠Y*τ X := by
  by_contra! h
  have hx := nonzero hn
  have hh : ∀ τ : Gal(K/ℚ),τ (Y/X)=Y/X := by
    intro τ
    rw [map_div₀,div_eq_div_iff ((map_ne_zero τ).mpr hx) hx,mul_comm (τ Y)]
    exact h τ
  obtain ⟨r,hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=ℚ) (Y/X)).mpr hh
  let φ := Arch.emb K 0
  apply hn φ
  refine ⟨1,r,Or.inl one_ne_zero,?_⟩
  have he : (r:K)*X=Y := by
    change algebraMap ℚ K r*X=Y
    rw [hr,div_mul_cancel₀ _ hx]
  rw [Rat.cast_one,one_mul]
  simpa only [map_mul,map_ratCast] using (congrArg φ he).symm

def markShare (P : Gain.Profile) (X Y U V : K) (σ : Gal(K/ℚ)) :=
  if σ X*V=σ Y*U then R (rev P)/(Fintype.card Gal(K/ℚ):ℝ) else 0

theorem shares_total (K : Type) [Field K] [NumberField K] (P : Gain.Profile) :
    (∑ _ : Gal(K/ℚ), R (rev P)/(Fintype.card Gal(K/ℚ):ℝ))=R (rev P) := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

theorem shares_half [IsGalois ℚ K] (hs : Positive.Supported P) (hn : nonrational X Y)
    (hu : U≠0 ∨ V≠0) :
    2*(∑ σ : Gal(K/ℚ),markShare P X Y U V σ) ≤ R (rev P) := by
  obtain ⟨τ,hτ⟩ := moved hn
  let f := markShare P X Y U V
  have he : (∑ σ : Gal(K/ℚ),f (σ*τ))=∑ σ : Gal(K/ℚ),f σ :=
    Equiv.sum_comp (Equiv.mulRight τ) f
  have hh (σ : Gal(K/ℚ)) : f σ+f (σ*τ) ≤ R (rev P)/(Fintype.card Gal(K/ℚ):ℝ) := by
    have hpos : 0<R (rev P)/(Fintype.card Gal(K/ℚ):ℝ) := div_pos (total_pos hs) (by positivity)
    unfold f markShare
    split_ifs with h k
    · exfalso
      apply hτ
      apply σ.injective
      rw [map_mul,map_mul]
      exact same_direction hu h k
    · rw [add_zero]
    · rw [zero_add]
    · rw [zero_add];exact hpos.le
  have hg := Finset.sum_le_sum (s:=Finset.univ) (fun σ _ => hh σ)
  rw [Finset.sum_add_distrib,he,shares_total K P,←two_mul] at hg
  exact hg

namespace Data
variable (d : Data X Y)

def stake (v : Site K) := mass v*d.w v

def onLine (U V : K) (v : Site K) :=
  if detAt (d.a v) U V=0 then d.stake v else 0

def Stable (P : Gain.Profile) :=
  ∀ U V : K, U≠0 ∨ V≠0 →
    (∑' v,d.onLine U V v) + (∑ σ,markShare P X Y U V σ) ≤
      ((∑' v,d.stake v)+R (rev P))/2

theorem stake_summable : Summable d.stake :=
  summable_of_hasFiniteSupport (d.support.mul_right mass)

theorem onLine_summable (U V : K) : Summable (d.onLine U V) := by
  apply summable_of_hasFiniteSupport
  apply d.support.subset
  intro v hv
  exact fun h => hv (by simp [onLine,stake,show d.w v=0 from h])

theorem same_flag (h : U≠0 ∨ V≠0) (u : Site K) (hu : detAt (d.a u) U V=0)
    (v : Site K) : detAt (d.a v) U V=0 ↔ cross (d.a u) (d.a v)=0 := by
  have ha : Basis (d.a u) (d.b u) := d.det u
  have hb : Basis (d.a v) (d.b v) := d.det v
  constructor
  · intro hv
    have he := same_direction h (sub_eq_zero.mp hu) (sub_eq_zero.mp hv)
    unfold cross
    exact_mod_cast sub_eq_zero.mpr he
  intro hv
  rcases ha.sign hb hv with he|he
  · rw [he];exact hu
  rw [he]
  simp only [detAt,Prod.fst_neg,Prod.snd_neg,Int.cast_neg,neg_mul]
  exact sub_eq_zero.mpr (congrArg Neg.neg (sub_eq_zero.mp hu))

theorem no_share (hn : nonrational X Y) (h : U≠0 ∨ V≠0) (u : Site K)
    (hu : detAt (d.a u) U V=0) (σ : Gal(K/ℚ)) : markShare P X Y U V σ=0 := by
  rw [markShare]
  apply ite_eq_right
  intro he
  have ha : Basis (d.a u) (d.b u) := d.det u
  apply ha.det_ne hn
  apply σ.injective
  rw [detAt,map_sub,map_mul,map_mul,map_intCast,map_intCast,map_zero]
  exact sub_eq_zero.mpr (same_direction h (sub_eq_zero.mp hu) he)

theorem signed_eq (h : U≠0 ∨ V≠0) (u : Site K) (hu : detAt (d.a u) U V=0) :
    (∑' v,d.signed (d.a u) v) = 2*(∑' v,d.onLine U V v) - (∑' v,d.stake v) := by
  have he (v : Site K) : d.signed (d.a u) v = 2*d.onLine U V v-d.stake v := by
    rw [signed,onLine,d.same_flag h u hu v,stake]
    split <;> ring
  simp_rw [he]
  rw [((d.onLine_summable U V).mul_left 2).tsum_sub d.stake_summable,tsum_mul_left]

theorem stable [IsGalois ℚ K] (hs : Positive.Supported P) (hn : nonrational X Y)
    (hb : d.balanced P) : d.Stable P := by
  intro U V hu
  by_cases h : ∃ u,detAt (d.a u) U V=0
  · obtain ⟨u,h⟩ := h
    have he := hb u
    rw [d.signed_eq hu u h] at he
    rw [Finset.sum_eq_zero (fun σ _ => d.no_share hn hu u h σ)]
    linarith only [he]
  have he : (∑' v,d.onLine U V v)=0 := by
    simp [onLine,show ∀ v,detAt (d.a v) U V≠0 from not_exists.mp h]
  have hh : 0≤∑' v,d.stake v :=
    tsum_nonneg fun v => mul_nonneg (Finite.nonneg K _ _) (d.nonneg v)
  rw [he]
  linarith only [hh,shares_half hs hn hu]

end Data
end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.moved
#print axioms FC.Fibre.ATG.H.Data.stable
