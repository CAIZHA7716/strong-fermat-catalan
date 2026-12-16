import NumberFieldFiniteHeight

/-! Group a summable family of logarithmic terms over the actual
prime ideals, retaining the local degree weights and all finite
places. The grouped family is itself summable. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.ATG.H
open Spectral NumberField Set

abbrev Site (K : Type) [Field K] := Σ q : Nat.Primes, Finite.Over K q

variable {K : Type} [Field K] [NumberField K]

def rational (v : Site K) := v.1.val
def label (v : Site K) := ((Finite.enumeration K v.1).symm v.2).val
def val (v : Site K) := Finite.valuation K v.1 v.2
def mass (v : Site K) := Finite.mass K v.1 v.2
def pull {D : Type} (f : ℕ → ℕ → D) (v : Site K) := f (rational v) (label v)

theorem label_mem (v : Site K) : label v∈Finite.above K (rational v) := by
  rw [rational,Finite.above_eq]
  exact Finset.mem_range.mpr ((Finite.enumeration K v.1).symm v.2).isLt

theorem label_val (v : Site K) : Finite.val K (rational v) (label v)=val v := by
  rw [rational,Finite.val_eq,label,Finite.prime_fin,Equiv.apply_symm_apply]
  rfl

theorem finite (f : Site K → ℝ) (s : Finset ℕ)
    (h : ∀ v, rational v∉s → f v=0) : Function.HasFiniteSupport f := by
  have hs : {q : Nat.Primes | q.val∈s}.Finite :=
    s.finite_toSet.preimage Subtype.val_injective.injOn
  let family := fun q : Nat.Primes => range (fun P : Finite.Over K q => (⟨q,P⟩ : Site K))
  apply (hs.biUnion (t:=family) (fun _ _ => Set.finite_range _)).subset
  rintro ⟨q,P⟩ hn
  have hq : q.val∈s := by
    by_contra ho
    exact hn (h ⟨q,P⟩ ho)
  exact Set.mem_iUnion₂.mpr ⟨q,hq,P,rfl⟩

def collect (f : Site K → ℝ) (q : ℕ) :=
  if h : q.Prime then ∑ P : Finite.Over K ⟨q,h⟩, f ⟨⟨q,h⟩,P⟩ else 0

theorem collect_sum {f : Site K → ℝ} (h : Summable f) :
    HasSum (collect f) (∑' v, f v) := by
  have hs : HasSum (collect f ∘ (Subtype.val : Nat.Primes → ℕ)) (∑' v, f v) := by
    rw [h.tsum_sigma]
    have hp : collect f ∘ (Subtype.val : Nat.Primes → ℕ) =
        fun q : Nat.Primes => ∑' P : Finite.Over K q, f ⟨q,P⟩ := by
      funext q
      rw [Function.comp_apply,collect,dite_eq_left q.prop,tsum_fintype]
    rw [hp]
    exact h.sigma.hasSum
  have hh := (hasSum_subtype_iff_indicator (s:={q : ℕ | q.Prime}) (f:=collect f)).mp hs
  have he : ({q : ℕ | q.Prime} : Set ℕ).indicator (collect f)=collect f := by
    funext q
    by_cases hp : q.Prime
    · exact indicator_of_mem hp _
    · rw [indicator_of_notMem hp,collect,dite_eq_right hp]
  rwa [he] at hh

theorem grouped (f : ℕ → ℕ → ℝ) (q : ℕ) :
    collect (fun v : Site K => mass v*pull f v) q =
      if q.Prime then weighted (Finite.finitePlaces K 1 1 1) f q else 0 := by
  by_cases hq : q.Prime
  · rw [collect,dite_eq_left hq,ite_eq_left hq]
    let p : Nat.Primes := ⟨q,hq⟩
    let F (P : Finite.Over K p) := f q ((Finite.enumeration K p).symm P).val
    refine (Finite.sum_eq K p F).symm.trans ?_
    apply Finset.sum_congr rfl
    intro n hn
    change n∈Finite.above K p.val at hn
    rw [Finite.above_eq] at hn
    let i : Fin (Fintype.card (Finite.Over K p)) := ⟨n,Finset.mem_range.mp hn⟩
    have he : Finite.prime K p n=Finite.enumeration K p i := Finite.prime_fin K p i
    rw [he]
    unfold F
    rw [Equiv.symm_apply_apply]
    rfl
  rw [collect,dite_eq_right hq,ite_eq_right hq]

end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.finite
#print axioms FC.Fibre.ATG.H.collect_sum
#print axioms FC.Fibre.ATG.H.grouped
