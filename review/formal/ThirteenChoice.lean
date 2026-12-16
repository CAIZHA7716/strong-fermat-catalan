import Joint13Base
import ATGEisen

/-! Selecting one legal column without losing the common chart
used by the additional joint estimates at 2 and 3. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Thirteen
open Jet Fibre Fibre.Spectral

def regularRow : Duo := ⟨⟨3,2,1.209⟩,⟨3,2,0.796⟩⟩
def stepRow : Duo := ⟨⟨1,1,1.209/3⟩,⟨1,1,0.796/3⟩⟩
def dyadicRow : Duo := ⟨⟨2,1,0.646⟩,⟨2,1,0.459⟩⟩
def triRow : Duo := ⟨⟨3/2,1/2,0.402⟩,⟨5/2,3/2,0.629⟩⟩

def menu (b : ℕ) (l : Bool) (r : ℝ) :=
  r=wt dyadicRow stepRow 0 l ∨ r=wt regularRow stepRow ((b:ℝ)-7) l ∨
  r=wt regularRow stepRow ((b:ℝ)-3) l ∨ r=wt triRow stepRow ((b:ℝ)-3) l ∨
  r=3/16 ∨ r=1/4 ∨ r=0

theorem finiteMenu (b : ℕ) : Choice.FiniteMenu (menu b) := by
  intro l
  simp only [menu,Set.ofPred_or,Set.ofPred_eq_eq_singleton]
  repeat' first | apply Set.Finite.union | exact Set.finite_singleton _

variable {K E I : Type} [Field K] [Field E] {ν : Val K} {j : Lift ν E}
    {P : Choice.Menu} {q : ℕ} {z w x : K} {g : ℝ}

def Joint (j : Lift ν E) (q : ℕ) (z w x : K) (P : Choice.Menu) (g : ℝ) :=
  ∀ a, Choice.Legal ν z w x P False a →
    Reading j (Choice.chart a) q (Choice.weight a) (Choice.fee a) g

theorem Joint.neutral (h : Joint j q z w x P g) (y : K) (hy : Row z w x y)
    (hv : Ge ν y 0) : Reading j y q 0 0 g := h (.inl y) ⟨hy,hv⟩

theorem Joint.active (h : Joint j q z w x P g) {l : Bool} {y : K} {r : ℝ}
    (hy : Flag z x l y) (hv : Ge ν y 0) (hr : 0≤r) (hp : P l r) :
    Reading j y q r (Test.cost (direction l)) g :=
  h (.inr (.inr (l,y,r))) ⟨hy,hv,hr,hp⟩

theorem Joint.columns (h : Joint j q z w x P g) : Columns j u q z w x P g where
  zero y hy hv := (h.neutral y hy hv).zero hv
  pos _ _ _ hy hv hr hp := (h.active hy hv hr hp).paid

variable {B N : ℕ} (s : PlacesData K B N)
    (z w : K) (X : I → K) (M : ℕ → Choice.Menu)

structure Selected (raw : I → ℕ → ℕ → ℝ) : Prop where
  onSupport : ∀ q∈s.p.S, ∀ l∈s.p.above q,
    ∃ (E : Type) (_ : Field E) (j : Lift (s.v q l) E), ∀ i,
      Joint j q z w (X i) (M q) (FeeBridge.perUnit u (raw i) q l)
  offSupport : ∀ i, Tail.Local s.p s.v z w (X i) u (raw i)
  spectral : ∀ i, Tail.Irrational z (X i) →
    FeeBridge.AllPrimes s.p u (raw i) (height s z w X i)

def LocalData (value : Evaluator I K) := ∀ q, Nat.Prime q → ∀ l∈s.p.above q,
  ∃ (E : Type) (_ : Field E) (j : Lift (s.v q l) E), ∀ i a,
    allowed s z w X M (fun _ => False) i q l a →
      Reading j (Choice.chart a) q (Choice.weight a) (Choice.fee a)
        (Choice.normed u q (value i q l a))

variable [CharZero K] {value : Evaluator I K}

theorem pick (pair : Eisen z w) (hf : ∀ q, Choice.FiniteMenu (M q))
    (hd : LocalData s z w X M value) (q l : ℕ) :
    ∃ f : I → Choice.Index K, q.Prime → l∈s.p.above q →
      (∀ i, allowed s z w X M (fun _ => False) i q l (f i)) ∧
      ∃ (E : Type) (_ : Field E) (j : Lift (s.v q l) E), ∀ i,
        Joint j q z w (X i) (menuAt s M q) (Choice.normed u q (value i q l (f i))) := by
  classical
  by_cases h : q.Prime ∧ l∈s.p.above q
  · obtain ⟨E,inst,j,hj⟩ := hd q h.1 l h.2
    have hfin : Choice.FiniteMenu (menuAt s M q) := by
      unfold menuAt;split
      · exact hf _
      exact Choice.finite_empty
    have available (i) : ∃ a, allowed s z w X M (fun _ => False) i q l a ∧
        Joint j q z w (X i) (menuAt s M q) (Choice.normed u q (value i q l a)) := by
      have hh := hj i
      simp only [allowed,extraAt,and_false] at hh ⊢
      obtain ⟨a,r,ha,rfl,hc⟩ := Choice.maximize_raw
        (F:=fun b r => value i q l b=r)
        (read:=fun b g => Reading j (Choice.chart b) q (Choice.weight b) (Choice.fee b) g)
        u q supported.mass_pos (Choice.finite pair hfin (s.v q l) (X i) False)
        (Choice.nonempty _ _ _ _ _ _) (fun a ha => ⟨_,rfl,hh _ ha⟩)
        (fun _ _ _ ht he => ht.mono he)
      exact ⟨a,ha,hc⟩
    choose f h₀ h₁ using available
    exact ⟨f,fun _ _ => ⟨h₀,E,inst,j,h₁⟩⟩
  exact ⟨fun _ => .inl 0,fun hp hl => (h ⟨hp,hl⟩).elim⟩

theorem select (pair : Eisen z w) (hf : ∀ q, Choice.FiniteMenu (M q))
    (hd : LocalData s z w X M value)
    (sp : Comparison s z w X u M (fun _ => False) value) :
    ∃ raw, Selected s z w X M raw := by
  choose f h using pick s z w X M pair hf hd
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
    exact Tail.sample (hj i).columns
  · intro i hi
    exact sp i hi (a i) (fun q hp l hl => (h q l hp hl).1 i)

end FC.Thirteen
#print axioms FC.Thirteen.select
