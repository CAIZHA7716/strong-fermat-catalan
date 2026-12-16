import SpectralSelect
import ColumnChoiceBasis

/-! Homogeneous Eisenstein coordinates. A legal chart on L/R gives an
integral unimodular basis for the true scaled row. The comparison uses
the infinite-place metric and the full sum of finite row contents. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Spectral
open Jet

variable {K I : Type} [Field K] {B N : ℕ}

theorem sum_of_support {p : Places B N} {f : ℕ → ℕ → ℝ}
    (h : ∀ q, Nat.Prime q → q∉p.S → ∀ l∈p.above q, f q l=0) :
    Tail.sumAll p f=total p f := by
  unfold Tail.sumAll total
  rw [tsum_eq_sum (s:=p.S) (by
    intro q ho
    by_cases hq : q.Prime
    · rw [ite_eq_left hq,weighted,Finset.sum_eq_zero (fun l hl =>
        mul_eq_zero_of_right _ (h q hq ho l hl)),zero_mul]
    · rw [ite_eq_right hq])]
  exact Finset.sum_congr rfl fun q hq => ite_eq_left (p.prime q hq)

theorem scale_basis {A D y t : K} {u S : ℝ} (ht : t≠0)
    (h : Choice.Coordinates A D y u S) :
    Choice.Coordinates (t*A) (t*D) y u S := by
  obtain ⟨a,b,he,⟨c,hc,hA,hD⟩,hi,hh⟩ := h
  exact ⟨a,b,he,⟨t*c,mul_ne_zero ht hc,by rw [hA,mul_assoc],by rw [hD,mul_assoc]⟩,hi,hh⟩

structure EisenRows (K I : Type) [Field K] where
  z : K
  L : I → K
  R : I → K
  hz : z^2+z+1=0

namespace EisenRows
variable (r : EisenRows K I) (s : PlacesData K B N)
  (P : Gain.Profile) (M : ℕ → Choice.Menu) (extra : ℕ → Prop)

def U (i : I) := r.L i/r.R i
def X (i : I) := r.R i-r.L i
def Y (i : I) := r.z*r.R i-r.z^2*r.L i
def row (i : I) (q l : ℕ) := (min (s.v q l (r.X i)) (s.v q l (r.Y i))).untop₀
def whole (i : I) :=
  (∑ k∈s.embeddings, s.weight k *
    (Real.log (Gauss.ellipsoid (s.emb k r.z) (s.emb k (r.L i)) (s.emb k (r.R i)))/2)) -
      Tail.sumAll s.p (r.row s i)

def allowedAt := allowed s r.z (r.z^2) r.U M extra

def permitted (i : I) (pick : ℕ → ℕ → Choice.Index K) : Prop :=
  ∀ q, Nat.Prime q → ∀ l∈s.p.above q,
    let a := pick q l
    r.allowedAt s M extra i q l a ∧
    Ge (s.v q l) (Choice.chart a) 0 ∧ 0≤Choice.weight a ∧
    (q∉s.p.S → Choice.weight a=0) ∧
    Choice.Coordinates (r.X i) (r.Y i) (Choice.chart a) (Choice.weight a) (Choice.fee a)

def comparison (value : Evaluator I K) := ∀ i, Tail.Irrational r.z (r.U i) →
  ∀ pick, r.permitted s M extra i pick →
    FeeBridge.AllPrimes s.p P (evaluated value pick i) (r.whole s i)

def source : Prop := ∃ value, Local s r.z (r.z^2) r.U P M extra value ∧
  r.comparison s P M extra value

variable [CharZero K]

theorem permit (hr : ∀ i, r.R i≠0) (i : I) (pick : ℕ → ℕ → Choice.Index K)
    (h : ∀ q, Nat.Prime q → ∀ l∈s.p.above q,
      r.allowedAt s M extra i q l (pick q l)) :
    r.permitted s M extra i pick := by
  intro q hq l hl
  have ha := h q hq l hl
  have h₁ := Choice.integral ha
  refine ⟨ha,h₁.1,h₁.2,weight_support s r.z (r.z^2) r.U M extra ha,?_⟩
  have hw := scale_basis (hr i) (Choice.basis (eisen r.hz) ha)
  rw [show r.X i=r.R i*(1-r.U i) by unfold X U;field_simp [hr i],
    show r.Y i=r.R i*(r.z-r.z^2*r.U i) by unfold Y U;field_simp [hr i]]
  exact hw

theorem picks (hr : ∀ i, r.R i≠0) (hs : Positive.Supported P)
    (hf : ∀ q, Choice.FiniteMenu (M q)) (src : r.source s P M extra) :
    ∃ raw : I → ℕ → ℕ → ℝ,
      (∀ q, Nat.Prime q → ∀ l∈s.p.above q,
        ∃ (E : Type) (_ : Field E) (j : Lift (s.v q l) E), ∀ i,
          let g := FeeBridge.perUnit P (raw i) q l
          Columns j P q r.z (r.z^2) (r.U i) (menuAt s M q) g ∧
            Choice.Extra j P q r.z (r.U i) (extraAt s extra q) g) ∧
      ∀ i, Tail.Irrational r.z (r.U i) → FeeBridge.AllPrimes s.p P (raw i) (r.whole s i) := by
  obtain ⟨value,loc,sp⟩ := src
  choose f h using pickAt s r.z (r.z^2) r.U P M extra value (eisen r.hz) hs hf loc
  let pick := fun (i : I) q l => f q l i
  refine ⟨fun i => evaluated value (pick i) i,?_,?_⟩
  · intro q hq l hl
    exact (h q l hq hl).2
  · intro i hi
    exact sp i hi (pick i) (r.permit s M extra hr i _ (fun q hq l hl => (h q l hq hl).1 i))

end EisenRows
end FC.Fibre.Spectral
#print axioms FC.Fibre.Spectral.sum_of_support
#print axioms FC.Fibre.Spectral.EisenRows.permit
#print axioms FC.Fibre.Spectral.EisenRows.picks
