import ZeroChart
import Tests23

/-! Pole sites, before averaging. The costs for the exceptional primes
and the vanishing loss for six of the good marks follow from the
same argument. No order on roots is assumed to work at two places. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace FC.Jet
open Fibre Fibre.Test Gain

def bigCost (q : ℕ) (m : ℝ) : ℝ :=
  if q=2 then max 0 (2-(m-6)/6) else if q=3 then 1/2 else 0
def littleCost (q : ℕ) (m : ℝ) : ℝ :=
  if q=2 then max 0 (2-(m-6)/18)
  else if q=3 then max (1/2) (3-1/2-(1/3+m/18))
  else max 0 (1-m/18)

theorem cost_sign (q : ℕ) (m : ℝ) : 0≤bigCost q m ∧ 0≤littleCost q m := by
  unfold bigCost littleCost
  split_ifs <;> constructor <;> first | norm_num1;positivity | positivity

theorem test_pole {m : ℕ} (q : ℕ) (i : Quad) (hm : m≠0) :
    t24 q 0 m i =
      neutral f q (if i.1=0 then bigCost q m else littleCost q m) 0 := by
  unfold t24 data2 data3 data0 bigCost littleCost
  by_cases hq : q=2
  · subst q;split_ifs <;> first | rfl | contradiction
  by_cases ht : q=3
  · subst q;split_ifs <;> first | rfl | contradiction
  split_ifs <;> first | rfl | contradiction

variable {K E : Type} [Field K] [Field E] [CharZero K] {v : Val K} {j : Lift v E}
    {z w x : K} {m : ℝ} {q : ℕ}

theorem big_chart (s : At v q) (r : RationalLaw j) (u : Eisen z w)
    (hm : 13≤m) (h : PoleLarge j x (if q=2 then 1 else 0) (if q=3 then 1 else 0) m) :
    InChart j z w x (bigCost q m) := by
  obtain ⟨hx,hl⟩ := h
  have hn : x≠0 := by intro e;apply hx.ne;rw [e,inv_zero]
  refine InChart.reverse (chart_pos s r u.flip hx ?_ hl ?_ ?_) hn
  all_goals
    try unfold bigCost
    split_ifs <;> first | omega | linarith only [le_max_left (0:ℝ) (2-(m-6)/6),le_max_right (0:ℝ) (2-(m-6)/6),hm]

theorem little_chart (s : At v q) (r : RationalLaw j) (u : Eisen z w)
    (hm : 13≤m) (h : PoleSmall j x (if q=2 then 1 else 0) (if q=3 then 1 else 0) m) :
    InChart j z w x (littleCost q m) := by
  obtain ⟨hx,hl⟩ := h
  refine chart_pos s r u hx ?_ hl ?_ ?_
  all_goals
    try unfold littleCost
    split_ifs <;> first | omega |
      linarith only [hm,le_max_left (0:ℝ) (2-(m-6)/18),
        le_max_left (1/2:ℝ) (3-1/2-(1/3+m/18)),le_max_left (0:ℝ) (1-m/18),
        le_max_right (0:ℝ) (2-(m-6)/18),
        le_max_right (1/2:ℝ) (3-1/2-(1/3+m/18)),le_max_right (0:ℝ) (1-m/18)]

theorem pole_tests {n : ℕ} {a : ℚ} {X : Fin 4 → PairIdx 3 → K} {W : Fin 4 → K}
    {g e : Quad → ℝ} (s : At v q) (r : RationalLaw j) (u : Eisen z w)
    (hn : 13≤n) (hp : Eqv v (a:K) (-(n:ℝ))) (p : Split4 (a:K) X W)
    (he : ∀ i, 0≤e i)
    (hread : ∀ i : Quad, CanRead j f q z w (X i.1 i.2) (g i)) :
    ∃ σ : Equiv.Perm Quad, ∀ i, t24 q 0 n i (g (σ i)) (e (σ i)) := by
  have hm : (13:ℝ)≤n := by exact_mod_cast hn
  obtain ⟨σ,hσ⟩ := group_poles s r hm hp p
  let τ : Equiv.Perm Quad := Equiv.prodCongr σ (Equiv.refl _)
  refine ⟨τ,fun i => ?_⟩
  rw [test_pole q i (by omega)]
  have h0 := hσ i.1 i.2
  have hs := cost_sign q n
  by_cases hi : i.1=0
  · rw [ite_eq_left hi] at h0 ⊢
    exact (big_chart s r u hm h0).read (hread (τ i)) hs.1 (he _)
  · rw [ite_eq_right hi] at h0 ⊢
    exact (little_chart s r u hm h0).read (hread (τ i)) hs.2 (he _)

end FC.Jet
#print axioms FC.Jet.pole_tests
