import PositiveGainTransport
import Mathlib.Topology.Instances.Rat

/-! A reading template can be given just on rational lattice shifts.
Monotonicity under shrinking the lattice and translation by a common
shift imply continuity. Indexing the template by the three slot
orders removes any separate uniformity or integrability assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Positive
open Gain Real Set Topology
open scoped NNReal

/-- The two shifts use units of log p. -/
structure Moves (q k : ℕ) (f : ℚ → ℚ → ℝ) : Prop where
  mono : ∀ a b a' b', a≤a' → b≤b' → f a b≤f a' b'
  add : ∀ a b t : ℚ, f (a+t) (b+t)=f a b+(q:ℝ)^k*t

def balanced (f : ℚ → ℚ → ℝ) (x : ℚ) := f (x/2) (-(x/2))

variable {q k : ℕ} {f : ℚ → ℚ → ℝ}

theorem Moves.rise (h : Moves q k f) (x y : ℚ) :
    balanced f x - balanced f y ≤ ((q:ℝ)^k/2)*|(x:ℝ)-y| := by
  let t := |x-y|/2
  have h₀ := le_abs_self (x-y)
  have h₁ := neg_le_abs (x-y)
  have hh := h.mono (x/2) (-(x/2)) (y/2+t) (-(y/2)+t)
    (by unfold t;linarith) (by unfold t;linarith)
  rw [h.add] at hh
  have ht : (t:ℝ) = |(x:ℝ)-y|/2 := by simp [t]
  rw [ht] at hh
  unfold balanced
  linarith

theorem Moves.lipschitz (h : Moves q k f) :
    LipschitzWith ⟨(q:ℝ)^k/2,by positivity⟩ (balanced f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [← Rat.dist_cast x y,Real.dist_eq,Real.dist_eq,abs_le]
  have hy := h.rise y x
  rw [abs_sub_comm (y:ℝ)] at hy
  have hh := neg_le_neg hy
  rw [neg_sub] at hh
  exact ⟨hh,h.rise x y⟩

def prolong (g : ℚ → ℝ) : ℝ → ℝ :=
  Rat.isDenseEmbedding_coe_real.isDenseInducing.extend g

theorem prolong.cont {g : ℚ → ℝ} (h : UniformContinuous g) :
    Continuous (prolong g) :=
  (uniformContinuous_uniformly_extend Rat.isUniformEmbedding_coe_real.isUniformInducing
    Rat.denseRange_cast h).continuous

theorem prolong.rat {g : ℚ → ℝ} (h : UniformContinuous g) (x : ℚ) :
    prolong g x=g x :=
  Rat.isDenseEmbedding_coe_real.isDenseInducing.extend_eq h.continuous x

theorem prolong.unique {g : ℚ → ℝ} {h : ℝ → ℝ} (hc : Continuous h)
    (he : ∀ x : ℚ, h x=g x) : prolong g=h :=
  Rat.isDenseEmbedding_coe_real.isDenseInducing.extend_unique he hc

def arity (a : Pattern) (k : ℕ) := if k=0 then a.1 else if k=1 then a.2.1 else a.2.2

theorem arity_eq (P : Profile) (p u : ℝ) (hk : k≤2) :
    arity (pattern P p u) k=Zero.orderAt P (p^k*u) := by
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> simp [arity,pattern]

structure Template (q : ℕ) where
  pivot : Pattern → ℕ → ℕ → ℚ → ℚ → ℝ
  moves : ∀ a k j, k≤2 → j<arity a k → Moves q k (pivot a k j)

def Template.shift (t : Template q) (a : Pattern) (k j : ℕ) :=
  if k≤2 ∧ j<arity a k then balanced (t.pivot a k j) else fun _ => (0:ℝ)

theorem Template.uc (t : Template q) (a : Pattern) (k j : ℕ) :
    UniformContinuous (t.shift a k j) := by
  unfold shift
  split
  · next h => exact (t.moves a k j h.1 h.2).lipschitz.uniformContinuous
  · exact uniformContinuous_const

def Template.column (t : Template q) (P : Profile) : Column P q where
  read u k j := prolong (t.shift (pattern P q u) k j)
  cont _ _ _ _ _ _ := prolong.cont (t.uc _ _ _)

theorem Template.rat (t : Template q) (P : Profile) (u : ℝ) (k j : ℕ) (x : ℚ) :
    (t.column P).read u k j x=t.shift (pattern P q u) k j x :=
  prolong.rat (t.uc _ _ _) x

theorem Template.uniform (t : Template q) (P : Profile) : (t.column P).uniform := by
  intro u _ v _ he x _
  have hl (k : ℕ) (hk : k≤2) :
      (t.column P).layers u k x=(t.column P).layers v k x := by
    rw [Column.layers,Column.layers,← arity_eq P q u hk,← arity_eq P q v hk,he]
    exact Finset.sum_congr rfl fun j _ => by rw [t.rat,t.rat,he]
  rw [Column.work,Column.work,hl 0 (by decide),hl 1 (by decide),hl 2 (by decide)]

theorem Template.integrable (t : Template q) {P : Profile} (hs : Supported P)
    (hq : Nat.Prime q) {w : ℝ} (hw : 0≤w) : (t.column P).integrable w :=
  (t.uniform P).integrable hs (by exact_mod_cast hq.two_le) hw

end FC.Positive
#print axioms FC.Positive.Moves.lipschitz
#print axioms FC.Positive.prolong.unique
#print axioms FC.Positive.Template.rat
#print axioms FC.Positive.Template.integrable
