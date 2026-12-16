import ColumnChoice
import Jet12PQ
import Jet12FourthRows

/-! The additional dyadic zero-weight request is restricted to
ord₂(B)=5. This works for either of the two finite menus used at
the twelve-point cover. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Jet.Choice
open Fibre Fibre.Project12

theorem finite12 (p : Local12.Plan) (m : ℕ) : FiniteMenu (menu p m) := by
  intro l
  simp only [menu,Set.ofPred_or,Set.ofPred_eq_eq_singleton]
  repeat' first | apply Set.Finite.union | exact Set.finite_singleton _

theorem finite_fourth (n m : ℕ) : FiniteMenu (fourthMenu n m) := by
  intro l
  simp only [fourthMenu,Set.ofPred_or,Set.ofPred_eq_eq_singleton]
  repeat' first | apply Set.Finite.union | exact Set.finite_singleton _

variable {K E : Type} [Field K] [Field E] [CharZero K] {ν : Val K} {j : Lift ν E}
    {z w x : K} {M : Menu} {P : Gain.Profile} {q m n : ℕ} {p : Local12.Plan}
    {F : Index K → ℝ → Prop}

theorem best12 (hq : q.Prime) (hs : Positive.Supported P) (pair : Eisen z w)
    (hm : FiniteMenu M)
    (get : ∀ a, Legal ν z w x M (q=2 ∧ m=5) a → ∃ r, F a r ∧ Computed j P q a r) :
    ∃ a r, Legal ν z w x M (q=2 ∧ m=5) a ∧ F a r ∧ Computed j P q a r ∧
      Data j P q m z w x M (normed P q r) := by
  obtain ⟨a,r,ha,hf,hc,h,he⟩ := best hq hs pair hm get
  exact ⟨a,r,ha,hf,hc,⟨h,he⟩⟩

theorem best_pq (hq : q.Prime) (pair : Eisen z w)
    (get : ∀ a, Legal ν z w x (menu p m) (q=2 ∧ m=5) a →
      ∃ r, F a r ∧ Computed j (PQ.profile p) q a r) :
    ∃ a r, Legal ν z w x (menu p m) (q=2 ∧ m=5) a ∧ F a r ∧
      Computed j (PQ.profile p) q a r ∧
      Data j (PQ.profile p) q m z w x (menu p m) (normed (PQ.profile p) q r) :=
  best12 hq (Positive.supported_plan p) pair (finite12 p m) get

theorem best_fourth (hq : q.Prime) (pair : Eisen z w)
    (get : ∀ a, Legal ν z w x (fourthMenu n m) (q=2 ∧ m=5) a →
      ∃ r, F a r ∧ Computed j Gain.f q a r) :
    ∃ a r, Legal ν z w x (fourthMenu n m) (q=2 ∧ m=5) a ∧ F a r ∧
      Computed j Gain.f q a r ∧
      Data j Gain.f q m z w x (fourthMenu n m) (normed Gain.f q r) :=
  best12 hq Positive.supported_f pair (finite_fourth n m) get

end FC.Jet.Choice
#print axioms FC.Jet.Choice.best12
#print axioms FC.Jet.Choice.best_pq
#print axioms FC.Jet.Choice.best_fourth
