import Jet12Unit
import Jet12Orbit

/-! At a place where the numerator is divisible by q, locate the
active flag on every mark. The factorization need not be irreducible.
The hypothesis m≥4 is enough for both the quartic and PQ applications. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Fibre.Project12
open Jet Infinity12

def depth (q m : ℕ) (l : Bool) : ℝ :=
  if q=3 then (m:ℝ)/2-3/2+(if l then 1 else 0) else (m:ℝ)/2

def credit (q : ℕ) (l : Bool) : ℝ := if l then 0 else if q=3 then 1/2 else 0

variable {K E : Type} [Field K] [Field E] {v : Val K}
    {q m c B C : ℕ} {x z w : K} {l : Bool} {u : ℚ} {X : PairIdx 6 → K}

def Hit (j : Lift v E) (z x : K) (l : Bool) (q m : ℕ) (e : ℝ) :=
  Located j z x l (depth q m l) (depth q m l-rootCost q m) ∧ credit q l≤e

variable [CharZero K]

theorem hit (j : Lift v E) (nv : Normal v q) (hq : q.Prime) (pair : Eisen z w)
    (hb : 0<B) (hc : 0<C) (hr : |u|=(B:ℚ)/C) (hm : 4≤B.factorization q)
    (hC : C.factorization q=0) (hf : root (u:K) x)
    (he : Eqv v (x^3-eps l) ((B.factorization q:ℝ)/2)) :
    Hit j z x l q (B.factorization q) (adj v z w x q c) := by
  have s := normal_at nv
  have h₀ : 4≤(B.factorization q:ℝ) := by exact_mod_cast hm
  have hij := j_order nv hb hc hr
  rw [hC,Nat.cast_zero,sub_zero] at hij
  have hx := root_unit s hf hij (by linarith)
  have ht : Eqv v (x^3) 0 := (hx.pow 3).shift (by simp)
  obtain ⟨h₁,h₂⟩ := rootCost_bounds q (B.factorization q)
  have h₃ := rational_square j nv hq hb hc hr (Or.inr hC)
    (show B.factorization q+C.factorization q=B.factorization q by rw [hC,add_zero]) (rad_sq hf)
  have h₄ := rad_close s ht he (by linarith only [h₀,s.sum,s.hb]) h₁ h₃
  have hn := adj_nonneg nv pair x c
  by_cases hq' : q=3
  · subst q
    have hK : rootCost 3 (B.factorization 3)=1 := by simp [rootCost]
    rw [hK] at h₄
    refine ⟨?_,?_⟩
    · rw [hK,depth,ite_eq_left rfl]
      exact flag_three j nv pair.canonical.1 (by linarith) he h₄
    cases l
    · rw [pair.canonical.2]
      exact adj_three nv pair.canonical.1 (by linarith) he c
    exact hn
  refine ⟨?_,by simpa [credit,hq'] using hn⟩
  rw [depth,ite_eq_right hq']
  exact flag_other_at j nv hq' pair.canonical.1 h₁ (by linarith) he h₄

theorem active (j : Lift v E) (nv : Normal v q) (hq : q.Prime)
    (pair : Eisen z w) (hb : 0<B) (hc : 0<C) (hr : |u|=(B:ℚ)/C)
    (hp : B.gcd C=1) (o : Orbit u X) (opp : Opposed X) (hm : 4≤B.factorization q) :
    ∃ τ : Equiv.Perm (PairIdx 6), ∀ i,
      Hit j z (X (τ i)) i.1 q (B.factorization q)
        (adj v z w (X (τ i)) q (C.factorization q)) := by
  have hC := other_zero hq (by rw [Nat.gcd_comm,hp] : C.gcd B=1) (by omega)
  have hv := j_order nv hb hc hr
  rw [hC,Nat.cast_zero,sub_zero] at hv
  obtain ⟨τ,hτ⟩ := orient (normal_at nv) o opp hv (by exact_mod_cast hm)
  exact ⟨τ,fun i => hit j nv hq pair hb hc hr hm hC (o.eqn _) (hτ i)⟩

end FC.Fibre.Project12
#print axioms FC.Fibre.Project12.active
