import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
Dyadic descent from two linear spectral comparisons. A single chain
of thresholds suffices for the disjunction of the two bad events.
All constants for the comparisons are rounded upwards at scale 10^5.
-/
set_option autoImplicit false
namespace SFC12.Dyadic
open Real

structure Plan where
  h : ℕ
  square : ℕ
  last : ℕ
  steps : List (ℕ × ℕ)

def advance (h k r d : ℕ) : Bool :=
  decide (131304*r*69315 + 100000*d < 31304*h*100000 ∧
    100000*r*69315 + 100000*d < 31304*k*69314)

def valid (p : Plan) (kb : ℕ × ℕ) : Bool :=
  (p.steps.all fun z => advance p.h kb.1 z.1 z.2) &&
    decide (p.square < 3564*p.h ∧ 100000*(100000*p.h+p.last) < 131304*kb.1*69314 ∧
      100000*p.h < 3*kb.2*69314)

/-- At level q the only condition is q log 2 ≤ X-Y.
The next pair contains the next level and the current L36 cost. -/
def estimates (X Y : ℝ) (a last : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | q, [] => q*log 2 ≤ X-Y → 131304*Y ≤ 100000*X+last ∧ 3564*X ≤ a
  | q, (r,d)::l => (q*log 2 ≤ X-Y → 131304*Y ≤ 100000*X+d) ∧ estimates X Y a last r l

theorem lower : (69314 : ℝ) ≤ 100000*log 2 := by linarith [log_two_gt_d9]
theorem upper : 100000*log 2 ≤ (69315 : ℝ) := by linarith [log_two_lt_d9]

variable {X Y : ℝ} {q r d h k b a last : ℕ}

theorem step (ok : advance h k r d = true) (bad : (h:ℝ) ≤ X ∨ k*log 2 ≤ Y)
    (ineq : 131304*Y ≤ 100000*X+d) : r*log 2 ≤ X-Y := by
  unfold advance at ok
  obtain ⟨oh,ok⟩ := of_decide_eq_true ok
  have low := mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α := ℝ) k)
  have high := mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α := ℝ) r)
  rcases bad with h₁|h₂
  · have h' : 131304*(r:ℝ)*69315+100000*d < 31304*h*100000 := by exact_mod_cast oh
    linarith only [h₁,h',ineq,high]
  · have h' : 100000*(r:ℝ)*69315+100000*d < 31304*k*69314 := by exact_mod_cast ok
    linarith only [h₂,h',ineq,low,high]

theorem exclude (s : List (ℕ × ℕ))
    (hs : s.all (fun z => advance h k z.1 z.2) = true)
    (ha : a < 3564*h) (hd : 100000*(100000*h+last) < 131304*k*69314)
    (bad : (h:ℝ) ≤ X ∨ k*log 2 ≤ Y)
    (e : estimates X Y a last q s) (hq : q*log 2 ≤ X-Y) : False := by
  induction s generalizing q with
  | nil =>
    rw [estimates] at e
    obtain ⟨eden,esq⟩ := e hq
    have ha' : (a:ℝ) < 3564*h := by exact_mod_cast ha
    have hd' : 100000*(100000*(h:ℝ)+last) < 131304*k*69314 := by exact_mod_cast hd
    have low := mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α := ℝ) k)
    rcases bad with h₁|h₂
    · linarith only [h₁,esq,ha']
    · linarith only [h₂,esq,ha',hd',low,eden]
  | cons z s ih =>
    obtain ⟨r,d⟩ := z
    rw [List.all_cons,Bool.and_eq_true] at hs
    rw [estimates] at e
    exact ih hs.2 e.2 (step hs.1 bad (e.1 hq))

theorem bounds (p : Plan) (ok : valid p (k,b) = true) (hle : Y ≤ X)
    (e : estimates X Y p.square p.last 0 p.steps) :
    X < p.h ∧ Y < k*log 2 ∧ X < 3*b*log 2 := by
  rw [valid,Bool.and_eq_true] at ok
  obtain ⟨ha,hd,hb⟩ := of_decide_eq_true ok.2
  have both : X < p.h ∧ Y < k*log 2 := by
    by_contra! he
    have bad : (p.h:ℝ) ≤ X ∨ k*log 2 ≤ Y :=
      or_iff_not_imp_left.mpr (fun h' => he (lt_of_not_ge h'))
    exact exclude _ ok.1 ha hd bad e (by simpa using sub_nonneg.mpr hle)
  have hl := mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α := ℝ) b)
  have hb' : 100000*(p.h:ℝ) < 3*b*69314 := by exact_mod_cast hb
  exact ⟨both.1,both.2,by linarith only [both.1,hb',hl]⟩
end SFC12.Dyadic
#check SFC12.Dyadic.bounds
#print axioms SFC12.Dyadic.bounds
