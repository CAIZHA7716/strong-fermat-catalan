import PoleTests

/-! The raw average at every pole, and a separate audit of the exact
effect of dividing the polynomial by 64 in the critical case. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FC.Jet
open Fibre Fibre.Test Gain Local24
variable {K E : Type} [Field K] [Field E] [CharZero K] {v : Val K} {j : Lift v E}
    {z w : K} {q : ℕ} {a : ℚ} {X : Fin 4 → PairIdx 3 → K} {W : Fin 4 → K}
    {g e : Quad → ℝ}

theorem pole_sum {n : ℕ} (hq : Nat.Prime q) (s : At v q) (r : RationalLaw j)
    (u : Eisen z w) (hn : 13≤n) (hp : Eqv v (a:K) (-(n:ℝ))) (p : Split4 (a:K) X W)
    (he : ∀ i, 0≤e i) (hread : ∀ i : Quad, CanRead j f q z w (X i.1 i.2) (g i)) :
    rawGain q 0 n ≤ (∑ i, (g i+e i))/24 := by
  obtain ⟨σ,h⟩ := pole_tests s r u hn hp p he hread
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => test24 hq (h i))
  have hc : (Fintype.card Quad:ℝ)=24 := by simp [Quad,PairIdx]
  have h₂ := ask24_bound (q:=q) (dvd_zero 3) (Or.inr hn)
  rw [hc] at h₂
  rw [show (∑ i, (g (σ i)+e (σ i)))=∑ i, (g i+e i) from Equiv.sum_comp σ (fun i => g i+e i)] at h₁
  linarith only [h₁,h₂]

theorem seventeen (s : At v 2) (r : RationalLaw j) (u : Eisen z w)
    (hp : Eqv v (a:K) (-17)) (p : Split4 (a:K) X W)
    (he : ∀ i, 0≤e i) (hread : ∀ i : Quad, CanRead j f 2 z w (X i.1 i.2) (g i)) :
    -(13/48) ≤ (∑ i, (g i+e i))/24 ∧
    -(1/48) ≤ (∑ i, (g i+e i))/24 + Mahler.credit 17 := by
  have h := pole_sum (n:=17) Nat.prime_two s r u (by decide) (by simpa using hp) p he hread
  norm_num [rawGain,twoRaw,pole2,loss2] at h
  norm_num [Mahler.credit]
  constructor <;> linarith only [h]

end FC.Jet
#print axioms FC.Jet.pole_sum
#print axioms FC.Jet.seventeen
