import ColumnChoice12
import HeightSum12Full
import HeightSum24Full

/-! Simultaneous choices of columns over a single field. There are
two inputs. Local calculations evaluate each legal single column.
The comparison allows one legal choice per place, with zero weight
off a fixed finite set. No dominance or mean estimate is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre
open Jet
namespace Spectral

structure PlacesData (K : Type) [Field K] (B N : ℕ) where
  p : Places B N
  v : ℕ → ℕ → Val K
  normalized : ∀ q, Nat.Prime q → ∀ l∈p.above q, Normal (v q l) q
  positive : ∀ q, Nat.Prime q → ∀ l∈p.above q, 0≤p.weight q l
  embeddings : Finset ℕ
  emb : ℕ → K →+* ℂ
  weight : ℕ → ℝ
  nonneg : ∀ k∈embeddings, 0≤weight k
  mass : ∑ k∈embeddings, weight k=1

variable {K I : Type} [Field K] {B N : ℕ}
    (s : PlacesData K B N) (z w : K) (X : I → K)
    (P : Gain.Profile) (M : ℕ → Choice.Menu) (extra : ℕ → Prop)

def arch (i : I) := ∑ k∈s.embeddings, s.weight k * Infinity24.atEmb (s.emb k) z w (X i)
def height (i : I) := arch s z w X i -
  Tail.sumAll s.p (fun q l => bottom (s.v q l) z w (X i))

def menuAt (q : ℕ) := if q∈s.p.S then M q else Choice.empty
def extraAt (q : ℕ) := q∈s.p.S ∧ extra q

def allowed (i : I) (q l : ℕ) :=
  Choice.Legal (s.v q l) z w (X i) (menuAt s M q) (extraAt s extra q)

abbrev Evaluator (I K : Type) := I → ℕ → ℕ → Choice.Index K → ℝ

variable (value : Evaluator I K)

def Local := ∀ q, Nat.Prime q → ∀ l∈s.p.above q,
  ∃ (E : Type) (_ : Field E) (j : Lift (s.v q l) E), ∀ i a,
    allowed s z w X M extra i q l a → Choice.Computed j P q a (value i q l a)

def evaluated (pick : ℕ → ℕ → Choice.Index K) (i : I) (q l : ℕ) :=
  value i q l (pick q l)

def Comparison := ∀ i, Tail.Irrational z (X i) → ∀ pick : ℕ → ℕ → Choice.Index K,
  (∀ q, Nat.Prime q → ∀ l∈s.p.above q, allowed s z w X M extra i q l (pick q l)) →
  FeeBridge.AllPrimes s.p P (evaluated value pick i) (height s z w X i)

def Represents (q l : ℕ) (f : I → Choice.Index K) :=
  (∀ i, allowed s z w X M extra i q l (f i)) ∧
  ∃ (E : Type) (_ : Field E) (j : Lift (s.v q l) E), ∀ i,
    let g := Choice.normed P q (value i q l (f i))
    Columns j P q z w (X i) (menuAt s M q) g ∧
      Choice.Extra j P q z (X i) (extraAt s extra q) g

variable [CharZero K]
theorem pickAt (pair : Eisen z w) (hs : Positive.Supported P)
    (hf : ∀ q, Choice.FiniteMenu (M q))
    (localData : Local s z w X P M extra value) (q l : ℕ) :
    ∃ f : I → Choice.Index K, q.Prime → l∈s.p.above q →
      Represents s z w X P M extra value q l f := by
  classical
  by_cases h : q.Prime ∧ l∈s.p.above q
  · obtain ⟨E,inst,j,hj⟩ := localData q h.1 l h.2
    have hfin : Choice.FiniteMenu (menuAt s M q) := by
      unfold menuAt;split
      · exact hf _
      exact Choice.finite_empty
    have available (i) : ∃ a, allowed s z w X M extra i q l a ∧
        Columns j P q z w (X i) (menuAt s M q) (Choice.normed P q (value i q l a)) ∧
        Choice.Extra j P q z (X i) (extraAt s extra q) (Choice.normed P q (value i q l a)) := by
      obtain ⟨a,r,ha,rfl,_,hc,he⟩ := Choice.best (x:=X i) (extra:=extraAt s extra q)
        (j:=j) (F:=fun b r => value i q l b=r) h.1 hs pair hfin
        (fun a ha => ⟨_,rfl,hj _ _ ha⟩)
      exact ⟨a,ha,hc,he⟩
    choose f h₀ h₁ using available
    exact ⟨f,fun _ _ => ⟨h₀,E,inst,j,h₁⟩⟩
  exact ⟨fun _ => .inl 0,fun hp hl => (h ⟨hp,hl⟩).elim⟩

end Spectral
end FC.Fibre
#print axioms FC.Fibre.Spectral.pickAt
