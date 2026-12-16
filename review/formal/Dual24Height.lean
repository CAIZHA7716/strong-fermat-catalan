import Dual24Arch
import Dual24Finite
import Dual24Marks
import HeightSum24Marks

/-! Normalized signed form with denominator N>0. Both comparisons use
the actual weighted embeddings and the unscaled finite Eisenstein row.
The exceptional shape only arises on the side a² + c¹³ = b³. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Thirteen.Dual
open Real Jet Fibre Fibre.Infinity24

variable {K I : Type} [Field K] {ι : Type*} {a b c A B N : ℕ}
    {t : ℤ} {z w : K} {U : I → K}

theorem normalized_exceptional {ζ u : ℂ} (ha : 0<a) (hc : 0<c) (ht : t≠0)
    (heq : (((c^13:ℕ):ℤ)-t).natAbs=a^2) (hζ : Mark.standard ζ)
    (hf : fiber (t:ℂ) ((c^13:ℕ):ℂ) u) (hp : Mark.RationalPoint ζ u) :
    a^2+c^13=t.natAbs ∧ Shape c := by
  have hn : (0:ℤ)<((c^13:ℕ):ℤ) := by positivity
  rcases le_total t ((c^13:ℕ):ℤ) with h|h
  · have eq : (a:ℤ)^2+t=((c^13:ℕ):ℤ) := by rw [←Nat.cast_pow];omega
    have hu := exceptional ha ht hn.ne' eq hζ (by simpa only [Int.cast_natCast] using hf) hp
      (show (((c^13:ℕ):ℤ)).natAbs=c^13 from Int.natAbs_natCast _)
    exact (hn.not_gt hu.1).elim
  · have eq : (a:ℤ)^2+ -t= -((c^13:ℕ):ℤ) := by rw [←Nat.cast_pow];omega
    have hg : fiber ((-t:ℤ):ℂ) ((-((c^13:ℕ):ℤ):ℤ):ℂ) u := by
      unfold fiber at *
      rw [Int.cast_neg,Int.cast_neg,Int.cast_natCast,neg_mul,neg_mul,hf]
    have hu := exceptional ha (neg_ne_zero.mpr ht) (neg_ne_zero.mpr hn.ne') eq hζ hg hp
      (show (-((c^13:ℕ):ℤ)).natAbs=c^13 by simp)
    exact ⟨by omega,hu.2⟩

theorem exceptional_or_irrational (hp : Primitive (a^2) (b^3) (c^13))
    (ht : t.natAbs=b^3) (heq : (((c^13:ℕ):ℤ)-t).natAbs=a^2)
    (pair : Eisen z w) (hf : ∀ i,fiber (t:K) ((c^13:ℕ):K) (U i)) :
    (a^2+c^13=b^3 ∧ Shape c) ∨ ∀ i, Tail.Irrational z (U i) := by
  by_cases h : a^2+c^13=b^3 ∧ Shape c
  · exact Or.inl h
  right
  intro i φ hφ
  have ha : 0<a := Nat.pos_of_ne_zero (fun e => by have := hp.1; simp [e] at this)
  have hc : 0<c := Nat.pos_of_ne_zero (fun e => by have := hp.2.2.1; simp [e] at this)
  have ht' : t≠0 := by have := hp.2.1;omega
  have hf' : fiber (t:ℂ) ((c^13:ℕ):ℂ) (φ (U i)) := by
    simpa only [map_intCast,map_natCast] using (hf i).map φ
  have he := normalized_exceptional ha hc ht' heq (eisen_image pair φ).1 hf' hφ
  exact h ⟨he.1.trans ht,he.2⟩

variable [Fintype I]

section
variable (hp : Primitive A B N) (ht' : t.natAbs=B)
    (ho : ∀ q, B.factorization q=0 ∨ 3≤B.factorization q)
    (pair : Eisen z w) (hcard : Fintype.card I=24) (hU : Function.Injective U)
    (hf : ∀ i, fiber (t:K) (N:K) (U i))
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (nonneg : ∀ k∈places, 0≤weight k) (unit : ∑ k∈places, weight k=1)
    (p : Places B N) (v : ℕ → ℕ → Val K)
    (nv : ∀ q : ℕ, q.Prime → ∀ l∈p.above q, Normal (v q l) q)

include hp ht' ho pair hcard hU hf nonneg unit nv

theorem heights_coarse :
    (∑ i, ((∑ k∈places, weight k * atEmb (φ k) z w (U i))-total p (row v z w U i)))+
      (∑ i, total p (adjust v z w U B i)) ≤
      (Fintype.card I:ℝ)*(ht A B N/24+log 2/2+log 3/4+0.337) := by
  have hh := finite_sum hp.2.1 hp.2.2.1 ht' hp.2.2.2.2.2.1 ho hcard hU hf p v nv z w
  have hb : t≠0 := by have := hp.2.1;omega
  have h₁ : t.natAbs≤mx A B N := by unfold mx;omega
  have h₂ : (N:ℤ).natAbs≤mx A B N := by unfold mx;omega
  have hf' : ∀ i, fiber (t:K) ((N:ℤ):K) (U i) := by simpa only [Int.cast_natCast] using hf
  exact combined_coarse hb h₁ h₂ pair hcard hU hf' φ places weight nonneg unit
    (fun i => total p (row v z w U i)) (fun i => total p (adjust v z w U B i))
    (by rw [ht'];exact hh.le)

theorem heights_fine (hj : 50000*N≤B) :
    (∑ i, ((∑ k∈places, weight k * atEmb (φ k) z w (U i))-total p (row v z w U i)))+
      (∑ i, total p (adjust v z w U B i)) ≤
      (Fintype.card I:ℝ)*(ht A B N/24+log 2/2+log 3/4+0.007) := by
  have hh := finite_sum hp.2.1 hp.2.2.1 ht' hp.2.2.2.2.2.1 ho hcard hU hf p v nv z w
  have hb : t≠0 := by have := hp.2.1;omega
  have hc : (N:ℤ)≠0 := by exact_mod_cast hp.2.2.1.ne'
  have hj' : 50000*(N:ℤ).natAbs≤t.natAbs := by rw [Int.natAbs_natCast,ht'];exact hj
  have hf' : ∀ i, fiber (t:K) ((N:ℤ):K) (U i) := by simpa only [Int.cast_natCast] using hf
  apply (combined_fine hb hc hj' pair hcard hU hf' φ places weight nonneg unit
    (fun i => total p (row v z w U i)) (fun i => total p (adjust v z w U B i))
    (by rw [ht'];exact hh.le)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [ht']
  linarith only [show lg B≤ht A B N from lg_le (by unfold mx;omega)]

end

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.exceptional_or_irrational
#print axioms FC.Thirteen.Dual.heights_coarse
#print axioms FC.Thirteen.Dual.heights_fine
