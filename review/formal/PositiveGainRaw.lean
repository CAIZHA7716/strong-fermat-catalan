import PositiveGainTemplate

/-! Final interface in rational shifts. The joint output laws are
tested only on the slot patterns that occur. The same raw gain in
logarithmic units is used on both sides of the spectral comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Positive
open Gain Fibre Fibre.Test Jet Set

variable {q k : ℕ} {P : Profile}

/-- Sets of attainable output valuations on the current kernel.
Larger shifts impose more conditions. Adding the same shift to
both coordinates translates all the nonzero output valuations. -/
structure Lattice (q k : ℕ) (f : ℚ → ℚ → ℝ) where
  values : ℚ → ℚ → Set ℝ
  least : ∀ a b, IsLeast (values a b) (f a b)
  shrink : ∀ a b a' b', a≤a' → b≤b' → values a' b' ⊆ values a b
  translate : ∀ a b t : ℚ,
    values (a+t) (b+t)=(fun x : ℝ => x+(q:ℝ)^k*t) '' values a b

theorem Lattice.moves {f : ℚ → ℚ → ℝ} (h : Lattice q k f) : Moves q k f where
  mono a b c d ha hb := (h.least a b).2 (h.shrink a b c d ha hb (h.least c d).1)
  add a b t := by
    have hx := h.least (a+t) (b+t)
    rw [h.translate] at hx
    apply le_antisymm (hx.2 ⟨f a b,(h.least a b).1,rfl⟩)
    obtain ⟨x,hv,he⟩ := hx.1
    exact (add_le_add_left ((h.least a b).2 hv) _).trans_eq he

def used (P : Profile) (q : ℕ) := pattern P q '' Ico 1 (q:ℝ)

theorem used_finite (P : Profile) (q : ℕ) (hs : Supported P) : (used P q).Finite := by
  apply (patterns.finite_toSet).subset
  rintro _ ⟨u,_,rfl⟩
  exact pattern_mem hs.sorted q u

variable {E K : Type} [Field E] [Field K] {ν : Jet.Val K}
    {j : Jet.Lift ν E} {y : K} {t : Template q} {Y Z : E} {v : Jet.Val E}

def Template.rows (t : Template q) (P : Profile) (v : Jet.Val E) (Y Z : E) :=
  ∀ a∈used P q, ∀ k≤2, 0<arity a k → ∀ x : ℚ, 0≤x →
    Outputs v Y Z (arity a k) ((q:ℝ)^k*x) (t.shift a k 0 x) (t.shift a k 1 x)

def Template.upper (t : Template q) (P : Profile) (v : Jet.Val E) (Y Z : E) :=
  ∀ a∈used P q, a.1=2 → 0<a.2.1 →
    FirstOutput v q Y Z (t.shift a 1 0 0) ∧
    (a.2.1=2 → LastOutput v q Y Z (t.shift a 1 1 0))

theorem Template.rows.outputs (h : t.rows P v Y Z) : (t.column P).outputs v Y Z := by
  intro u hu k hk hn x hx
  have hv := h (pattern P q u) ⟨u,hu,rfl⟩ k hk
  rw [arity_eq P q u hk] at hv
  rw [t.rat,t.rat]
  exact hv hn x hx

theorem Template.upper.pairs (h : t.upper P v Y Z) :
    (t.column P).pairOutputs v Y Z := by
  intro u hu hn hm
  have hv (i : ℕ) := t.rat P u 1 i 0
  simp only [Rat.cast_zero] at hv
  rw [hv]
  have ht := h (pattern P q u) ⟨u,hu,rfl⟩ hn hm
  exact ⟨ht.1,fun hj => by rw [hv]; exact ht.2 hj⟩

variable {raw : ℕ → ℕ → ℝ} {i : ℕ} {w S : ℝ} {dir : Direction}

theorem Template.rows.active (h : t.rows P j.w (j.φ y) (j.φ y*j.L y))
    (hq : Nat.Prime q) (hf : S≤Test.cost dir)
    (hr : raw q i=((t.column P).amount w-S*w)*lg q) :
    Reading j y P q dir w (FeeBridge.perUnit P raw q i) :=
  h.outputs.raw_active (t.uniform P) hq hf hr

theorem Template.rows.zero (h : t.rows P j.w (j.φ y) (j.φ y*j.L y))
    (hq : Nat.Prime q) (hy : Ge ν y 0)
    (hT : t.upper P j.w (j.φ y) (j.φ y*j.L y))
    (hr : raw q i=(t.column P).amount 0*lg q) :
    Zero.Reading j y P q (FeeBridge.perUnit P raw q i) :=
  h.outputs.raw_zero (t.uniform P) hq hy hT.pairs hr

theorem Template.rows.large (h : t.rows P j.w (j.φ y) (j.φ y*j.L y))
    (hq : Nat.Prime q) (hy : Ge ν y 0) (hs : Supported P) (hp : 5≤q)
    (hr : raw q i=(t.column P).amount 0*lg q) :
    Zero.Reading j y P q (FeeBridge.perUnit P raw q i) :=
  h.outputs.raw_zero (t.uniform P) hq hy ((t.column P).large _ _ _ hs hp) hr

end FC.Positive
#print axioms FC.Positive.Lattice.moves
#print axioms FC.Positive.Template.rows.active
#print axioms FC.Positive.Template.rows.zero
#print axioms FC.Positive.Template.rows.large
