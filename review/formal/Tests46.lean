import Fourth
import Octic
import ProfileTests

/-! Local tests for the split quartic and the octic. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.Test
open Gain Refined Local12.Plan Mark Factors
open FC.Fibre.PQ

def t4 (n q b c : ℕ) (i : PairIdx 6) : Check :=
  let act (a : Duo) (t δ : ℝ) := duo a (delta six) f t δ .short .long i.1
  if q=2 then
    if b=0 then neutral f 2 (Quartic.h₂ c) 0
    else if b=4 then act Fourth.first 0 0 else act Fourth.base ((b:ℝ)-5) 0
  else if b=0 then if q=3 then neutral f 3 (1/2) 0 else neutral f q 0 0
  else
    let t := (b:ℝ)-Quartic.depth n
    if n=6 then
      if q=3 then act (ram six) t (1/2) else act (init six) t 0
    else if q=3 then act Fourth.ram t (1/2) else act Fourth.other t 0

def t8 (q b c : ℕ) (i : PairIdx 4) : Check :=
  if q=2 then neutral f3 2 (if c=0 then 3/2 else 1) (1/4)
  else if b=0 then neutral f3 q 0 0
  else duo Octic.first Octic.step f3 ((b:ℝ)-7) 0 .axis .slope i.1

theorem clean {q : ℕ} {P : Profile} {g e : ℝ} (hp : q.Prime)
    (v : neutral P q 0 0 g e) : 0≤g+e := by
  obtain ⟨_,he,hv⟩ := v
  rw [neg_zero] at hv
  exact add_nonneg (Zero.no_loss (by exact_mod_cast hp.two_le) hv) he

theorem test4 {n q b c : ℕ} {g e : ℝ} {i : PairIdx 6}
    (hp : q.Prime) (v : t4 n q b c i g e) :
    pairPay 6 (Fourth.wants n q b c) i ≤ g+e := by
  unfold t4 at v
  unfold pairPay Fourth.wants Fourth.wants2 Fourth.wantsOdd flat
  dsimp only at v ⊢
  split_ifs at v ⊢ <;>
    first | exact PQ.active v | simpa only [zero_sub] using f_loss2 v |
      simpa only [zero_sub] using f_loss3 v | exact clean hp v

theorem test8 {q b c : ℕ} {g e : ℝ} {i : PairIdx 4}
    (hp : q.Prime) (v : t8 q b c i g e) :
    pairPay 4 (Octic.request q b c) i ≤ g+e := by
  unfold t8 at v
  unfold pairPay Octic.request flat
  by_cases h : q=2
  · rw [ite_eq_left h] at v ⊢
    obtain ⟨_,he,hv⟩ := v
    rw [Nat.cast_ofNat] at hv
    exact (Zero.octic b c hv).trans (by linarith)
  rw [ite_eq_right h] at v ⊢
  split_ifs at v ⊢
  · exact clean hp v
  · simpa only [factor,Octic.active] using duo_bound v

def Source4 := ∀ (n z g d e u v : ℕ), 6≤n → Pair n (z^2) g d e u v →
    ∀ (j : ℚ) (U : ℂ), Ratio12 ((3-g)*z^2) (max d e) (min d e) j →
    fiber12 U j → (∀ (ζ V : ℂ), standard ζ → fiber12 V j → ¬RationalPoint ζ V) →
    Admits (max d e) (min d e) (outer12 (min d e) U) (Fees.fee Fees.F) (t4 n)

def Source8 := ∀ (x z y n : ℕ), 7≤n → Primitive (x^2) (z^4) (y^n) → x^2+z^4=y^n →
  (¬2∣y^n) → Sums.all8 (y^n) (z^4) → ∀ U, Fiber8 U (y^n) (z^4) →
  Admits (y^n) (z^4) (Octic.arch (z^4) U) (Fees.fee Fees.F3) t8

theorem read4 (s : Source4) : Fourth.Source := by
  intro n z g d e u v hn hp j U hj hu hall
  exact realize (s n z g d e u v hn hp j U hj hu hall) (fun _ h _ _ _ => test4 h)

theorem read8 (s : Source8) : Octic.Source := by
  intro x z y n hn hp he ho hall U hu
  exact realize (s x z y n hn hp he ho hall U hu) (fun _ h _ _ _ => test8 h)

end FC.Fibre.Test
#print axioms FC.Fibre.Test.read4
#print axioms FC.Fibre.Test.read8
