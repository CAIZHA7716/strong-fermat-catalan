import Jet12Active

/-! The two applications use the same local alternatives. The
parameter t measures the permissible loss at an inactive 2-adic
unit. Everywhere else the bound is independent of t. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FC.Fibre.Project12
open Jet Infinity12
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {x z w : K} {q m c A B N : ℕ} {u : ℚ} {X : PairIdx 6 → K}
    {l : Bool} {e t : ℝ}

def Estimate (j : Lift v E) (z w x : K) (t : ℝ) (q m c : ℕ) (l : Bool) (e : ℝ) : Prop :=
  if m=0 then InChart j z w x (quiet q c t) ∧ bonus q c≤e
  else Hit j z x l q m e

theorem Estimate.idle (h : Estimate j z w x t q m c l e) (hm : m=0) :
    InChart j z w x (quiet q c t) ∧ bonus q c≤e := by
  rw [Estimate,ite_eq_left hm] at h;exact h

theorem Estimate.used (h : Estimate j z w x t q m c l e) (hm : m≠0) :
    Hit j z x l q m e := by rw [Estimate,ite_eq_right hm] at h;exact h

variable [CharZero K]

theorem estimates (j : Lift v E) (nv : Normal v q) (hq : q.Prime)
    (pair : Eisen z w) (hp : Primitive A B N) (hr : Ratio12 A B N u)
    (hA : NoOddSimple A) (o : Orbit u X) (opp : Opposed X)
    (hB : B.factorization q=0 ∨ 4≤B.factorization q)
    (hN : N.factorization q=0 ∨ 4≤N.factorization q) (ht : 1≤t)
    (hd : q=2 → B.factorization q=0 → N.factorization q=0 → 2-(A.factorization 2:ℝ)/2≤t) :
    ∃ τ : Equiv.Perm (PairIdx 6), ∀ i,
      Estimate j z w (X (τ i)) t q (B.factorization q) (N.factorization q) i.1
        (adj v z w (X (τ i)) q (N.factorization q)) := by
  rcases hB with hb|hb
  · refine ⟨Equiv.refl _,fun i => ?_⟩
    rw [Estimate,ite_eq_left hb]
    exact ⟨passive j nv hq pair hp hr hA hb hN ht (fun h => hd h hb) (o.eqn _),
      adj_ge nv pair _ _⟩
  obtain ⟨τ,hτ⟩ := active j nv hq pair hp.2.1 hp.2.2.1 hr.1 hp.2.2.2.2.2.1 o opp hb
  refine ⟨τ,fun i => ?_⟩
  rw [Estimate,ite_eq_right (show B.factorization q≠0 by omega)]
  exact hτ i

end FC.Fibre.Project12
#print axioms FC.Fibre.Project12.estimates
