import MarkedReading

/-! Simultaneous selection for the actual charts at all finite places.
The same mark, flags and weights are used across the whole profile. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.Marked
open Jet Spectral

variable {K E I : Type} [Field K] [Field E] {ν : Val K} {j : Lift ν E}
    {P : Choice.Menu} {q : ℕ} {z w x : K} {g : ℝ}

variable {Ξ : Gain.Profile}

def Joint (Ξ : Gain.Profile) (j : Lift ν E) (q : ℕ) (z w x : K) (P : Choice.Menu) (g : ℝ) :=
  ∀ a, Choice.Legal ν z w x P False a →
    Reading Ξ j (Choice.chart a) q (Choice.weight a) (Choice.fee a) g

theorem Joint.neutral (h : Joint Ξ j q z w x P g) (y : K) (hy : Jet.Row z w x y)
    (hv : Ge ν y 0) : Reading Ξ j y q 0 0 g := h (.inl y) ⟨hy,hv⟩

theorem Joint.active (h : Joint Ξ j q z w x P g) {l : Bool} {y : K} {r : ℝ}
    (hy : Flag z x l y) (hv : Ge ν y 0) (hr : 0≤r) (hp : P l r) :
    Reading Ξ j y q r (Test.cost (direction l)) g :=
  h (.inr (.inr (l,y,r))) ⟨hy,hv,hr,hp⟩

theorem Joint.columns (hs : Positive.Supported Ξ) (h : Joint Ξ j q z w x P g) : Columns j Ξ q z w x P g where
  zero y hy hv := (h.neutral y hy hv).zero hs hv
  pos _ _ _ hy hv hr hp := (h.active hy hv hr hp).paid hs

variable {B N : ℕ} (s : PlacesData K B N)
    (z w : K) (X : I → K) (M : ℕ → Choice.Menu)

structure Selected (Ξ : Gain.Profile) (raw : I → ℕ → ℕ → ℝ) : Prop where
  onSupport : ∀ q∈s.p.S, ∀ l∈s.p.above q,
    ∃ (E : Type) (_ : Field E) (j : Lift (s.v q l) E), ∀ i,
      Joint Ξ j q z w (X i) (M q) (FeeBridge.perUnit Ξ (raw i) q l)
  offSupport : ∀ i, Tail.Local s.p s.v z w (X i) Ξ (raw i)
  spectral : ∀ i, Tail.Irrational z (X i) →
    FeeBridge.AllPrimes s.p Ξ (raw i) (height s z w X i)

def LocalData (Ξ : Gain.Profile) (value : Evaluator I K) := ∀ q, Nat.Prime q → ∀ l∈s.p.above q,
  ∃ (E : Type) (_ : Field E) (j : Lift (s.v q l) E), ∀ i a,
    allowed s z w X M (fun _ => False) i q l a →
      Reading Ξ j (Choice.chart a) q (Choice.weight a) (Choice.fee a)
        (Choice.normed Ξ q (value i q l a))

variable [CharZero K] {value : Evaluator I K}

theorem pick (hs : Positive.Supported Ξ) (pair : Eisen z w) (hf : ∀ q, Choice.FiniteMenu (M q))
    (hd : LocalData s z w X M Ξ value) (q l : ℕ) :
    ∃ f : I → Choice.Index K, q.Prime → l∈s.p.above q →
      (∀ i, allowed s z w X M (fun _ => False) i q l (f i)) ∧
      ∃ (E : Type) (_ : Field E) (j : Lift (s.v q l) E), ∀ i,
        Joint Ξ j q z w (X i) (menuAt s M q) (Choice.normed Ξ q (value i q l (f i))) := by
  classical
  by_cases h : q.Prime ∧ l∈s.p.above q
  · obtain ⟨E,inst,j,hj⟩ := hd q h.1 l h.2
    have hfin : Choice.FiniteMenu (menuAt s M q) := by
      unfold menuAt;split
      · exact hf _
      exact Choice.finite_empty
    have available (i) : ∃ a, allowed s z w X M (fun _ => False) i q l a ∧
        Joint Ξ j q z w (X i) (menuAt s M q) (Choice.normed Ξ q (value i q l a)) := by
      have hh := hj i
      simp only [allowed,extraAt,and_false] at hh ⊢
      obtain ⟨a,r,ha,rfl,hc⟩ := Choice.maximize_raw
        (F:=fun b r => value i q l b=r)
        (read:=fun b g => Reading Ξ j (Choice.chart b) q (Choice.weight b) (Choice.fee b) g)
        Ξ q hs.mass_pos (Choice.finite pair hfin (s.v q l) (X i) False)
        (Choice.nonempty _ _ _ _ _ _) (fun a ha => ⟨_,rfl,hh _ ha⟩)
        (fun _ _ _ ht he => ht.mono he)
      exact ⟨a,ha,hc⟩
    choose f h₀ h₁ using available
    exact ⟨f,fun _ _ => ⟨h₀,E,inst,j,h₁⟩⟩
  exact ⟨fun _ => .inl 0,fun hp hl => (h ⟨hp,hl⟩).elim⟩

theorem select (hs : Positive.Supported Ξ) (pair : Eisen z w) (hf : ∀ q, Choice.FiniteMenu (M q))
    (hd : LocalData s z w X M Ξ value)
    (sp : Comparison s z w X Ξ M (fun _ => False) value) :
    ∃ raw, Selected s z w X M Ξ raw := by
  choose f h using pick s z w X M hs pair hf hd
  let a := fun (i : I) q l => f q l i
  let raw := fun i => evaluated value (a i) i
  refine ⟨raw,?_,?_,?_⟩
  · intro q hq l hl
    obtain ⟨E,inst,j,hj⟩ := (h q l (s.p.prime q hq) hl).2
    refine ⟨E,inst,j,fun i => ?_⟩
    have hh := hj i
    rw [menuAt,ite_eq_left hq] at hh
    exact hh
  · intro i q hp _ l hl
    obtain ⟨E,inst,j,hj⟩ := (h q l hp hl).2
    exact Tail.sample ((hj i).columns hs)
  · intro i hi
    exact sp i hi (a i) (fun q hp l hl => (h q l hp hl).1 i)

end FC.Fibre.Marked
#print axioms FC.Fibre.Marked.select
