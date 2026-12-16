import SpectralPlaces

/-! Use the actual single-column selections place by place. For a
fixed mark the global inequality is invoked only once, on the selected
function. The coordinates outside S necessarily have zero weight. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.Spectral
open Jet

variable {K I : Type} [Field K] {B N : ℕ}
    (s : PlacesData K B N) (z w : K) (X : I → K)
    (P : Gain.Profile) (M : ℕ → Choice.Menu) (extra : ℕ → Prop)

structure Reads (raw : I → ℕ → ℕ → ℝ) : Prop where
  onSupport : ∀ q∈s.p.S, ∀ l∈s.p.above q,
    ∃ (E : Type) (_ : Field E) (j : Lift (s.v q l) E), ∀ i,
      let g := FeeBridge.perUnit P (raw i) q l
      Columns j P q z w (X i) (M q) g ∧ Choice.Extra j P q z (X i) (extra q) g
  offSupport : ∀ i, Tail.Local s.p s.v z w (X i) P (raw i)
  spectral : ∀ i, Tail.Irrational z (X i) → FeeBridge.AllPrimes s.p P (raw i) (height s z w X i)

def Source : Prop := ∃ value, Local s z w X P M extra value ∧ Comparison s z w X P M extra value

variable [CharZero K]
theorem select (pair : Eisen z w) (hs : Positive.Supported P)
    (hf : ∀ q, Choice.FiniteMenu (M q)) (src : Source s z w X P M extra) :
    ∃ raw, Reads s z w X P M extra raw := by
  obtain ⟨value,loc,sp⟩ := src
  choose f h using pickAt s z w X P M extra value pair hs hf loc
  let a := fun (i : I) q l => f q l i
  let raw := fun i => evaluated value (a i) i
  refine ⟨raw,?_,?_,?_⟩
  · intro q hq l hl
    obtain ⟨E,inst,j,hj⟩ := (h q l (s.p.prime q hq) hl).2
    refine ⟨E,inst,j,fun i => ?_⟩
    have hh := hj i
    rw [menuAt,ite_eq_left hq,extraAt,and_iff_right hq] at hh
    exact hh
  · intro i q hp _ l hl
    obtain ⟨E,inst,j,hj⟩ := (h q l hp hl).2
    exact Tail.sample (hj i).1
  · intro i hi
    exact sp i hi (a i) (fun q hp l hl => (h q l hp hl).1 i)

omit [CharZero K] in
theorem weight_support {i : I} {q l : ℕ} {a : Choice.Index K}
    (ha : allowed s z w X M extra i q l a) (h : q∉s.p.S) :
    Choice.weight a=0 := by
  unfold allowed menuAt extraAt at ha
  simp only [h,ite_false,false_and] at ha
  obtain ⟨y,rfl,_,_⟩ := Choice.plain ha
  rfl

end FC.Fibre.Spectral
#print axioms FC.Fibre.Spectral.select
#print axioms FC.Fibre.Spectral.weight_support
