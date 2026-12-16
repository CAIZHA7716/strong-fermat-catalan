import TestMark
import ModelBridge

/-! Per-place tests for the five profiles of the square / two powers
argument. At zero weight the input uses pointwise slot inequalities.
The ordinary mean losses are derived, including the W split at 2. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Test.PQ
open Real Gain Refined Mark Local12 Local12.Plan FC.Fibre.PQ

def test2 (p : Plan) (b c : ℕ) (j : Bool) : Check :=
  if p=dyadic then fun g e => 0≤e ∧ Zero.Valid d4 2 (5/2) (1/2) g
  else if b=0 then neutral (profile p) 2 (h₂ c) (if c=0 then 0 else 1/6)
  else if b%2=0 then duo (init p) (delta p) (profile p) (scale p ((b:ℝ)-start p)) 0 .short .long j
  else if b=7 then duo (odd₇ p) (delta p) (profile p) (scale p 0) 0 .short .long j
  else duo (odd₉ p) (delta p) (profile p) (scale p ((b:ℝ)-9)) 0 .short .long j

def test3 (p : Plan) (b c : ℕ) (j : Bool) : Check :=
  if b=0 then neutral (profile p) 3 (if p=dyadic then 1/2 else h₃ c) 0
  else duo (ram p) (delta p) (profile p) (scale p ((b:ℝ)-start p)) (1/2) .short .long j

def test0 (p : Plan) (q b c : ℕ) (j : Bool) : Check :=
  if b=0 then neutral (profile p) q (if c=0 then 0 else max 0 (1-(c:ℝ)/6)) 0
  else duo (init p) (delta p) (profile p) (scale p ((b:ℝ)-start p)) 0 .short .long j

def test (p : Plan) (q b c : ℕ) (i : PairIdx 6) : Check :=
  if q=2 then test2 p b c i.1 else if q=3 then test3 p b c i.1 else test0 p q b c i.1

theorem active {a b : Duo} {P : Profile} {t δ g e : ℝ} {j : Bool}
    (h : duo a b P t δ .short .long j g e) : a.read b P t δ (3/4) (1/12) j ≤ g+e :=
  by simpa only [factor] using duo_bound h

theorem passive2 {c : ℕ} {p : Plan} (hd : p≠dyadic) {g e : ℝ}
    (h : neutral (profile p) 2 (h₂ c) (if c=0 then 0 else 1/6) g e) :
    -loss₂ p c ≤ g+e := by
  obtain ⟨hh,he,hv⟩ := h
  rw [Nat.cast_ofNat] at hv
  cases p <;> simp only [profile,loss₂,reduceCtorEq,ite_false,ite_true,ne_eq,not_true_eq_false]
    at hd hv ⊢
  · linarith only [he,Zero.f_two hh hv]
  · linarith only [he,Zero.f_two hh hv]
  · linarith only [he,Zero.w_two hh hv]
  · linarith only [he,Zero.f_two hh hv]

theorem passive3 {c : ℕ} {p : Plan} {g e : ℝ}
    (h : neutral (profile p) 3 (if p=dyadic then 1/2 else h₃ c) 0 g e) :
    -loss₃ p c ≤ g+e := by
  obtain ⟨hh,he,hv⟩ := h
  rw [Nat.cast_ofNat] at hv
  cases p <;> simp only [profile,loss₃,reduceCtorEq,ite_false,ite_true] at hv hh ⊢
  · linarith only [he,Zero.f_three hh hv]
  · linarith only [he,Zero.d4_three hv]
  · linarith only [he,Zero.f_three hh hv]
  · linarith only [he,Zero.w_three hh hv]
  · linarith only [he,Zero.f_three hh hv]

theorem passive0 {q c : ℕ} {p : Plan} {g e : ℝ} (hq : 5≤(q:ℝ))
    (h : neutral (profile p) q (if c=0 then 0 else max 0 (1-(c:ℝ)/6)) 0 g e) :
    -loss₀ p c ≤ g+e := by
  obtain ⟨hh,he,hv⟩ := h
  cases p <;> simp only [profile,loss₀,reduceCtorEq,ite_false,ite_true] at hv ⊢
  all_goals
    first | have hl := Zero.f_large hq hh hv | have hl := Zero.w_large hq hh hv | have hl := Zero.d4_large hq hh hv
    split_ifs at hh hl ⊢ <;> linarith only [he,hh,hl]

theorem at2 {p : Plan} {b c : ℕ} {j : Bool} {g e : ℝ}
    (hel : eligible p b) (h : test2 p b c j g e) :
    ask p 2 b c j ≤ g+e := by
  unfold test2 at h
  by_cases hd : p=dyadic
  · subst p
    change b=5 at hel
    subst b
    simp only [ite_true] at h
    simp only [ask,show (5:ℕ)≠0 by decide,ite_false,ite_true,measure₂,flat]
    linarith only [h.1,Zero.d4_two h.2]
  simp only [hd,ite_false] at h
  simp only [ask,ite_true,measure₂,hd,ite_false]
  by_cases hz : b=0
  · rw [ite_eq_left hz] at h ⊢;exact passive2 hd h
  rw [ite_eq_right hz] at h ⊢
  split_ifs at h ⊢ <;> exact active h

theorem at3 {p : Plan} {b c : ℕ} {j : Bool} {g e : ℝ}
    (h : test3 p b c j g e) : ask p 3 b c j ≤ g+e := by
  unfold test3 at h
  simp only [ask,show (3:ℕ)≠2 by decide,ite_false,ite_true]
  by_cases hz : b=0
  · rw [ite_eq_left hz] at h ⊢;exact passive3 h
  · rw [ite_eq_right hz] at h ⊢;exact active h

theorem at0 {q b c : ℕ} {p : Plan} {j : Bool} {g e : ℝ}
    (hp : Nat.Prime q) (h₂ : q≠2) (h₃ : q≠3)
    (h : test0 p q b c j g e) : ask p q b c j ≤ g+e := by
  unfold test0 at h
  simp only [ask,h₂,h₃,ite_false]
  by_cases hz : b=0
  · rw [ite_eq_left hz] at h ⊢;exact passive0 (large hp h₂ h₃) h
  · rw [ite_eq_right hz] at h ⊢;exact active h

def Source : Prop := ∀ (p : Plan) (x B C : ℕ), Primitive (x^2) B C →
    Orders (start p) B → Orders 5 C → (p=dyadic → Orders 7 C) →
    eligible p (B.factorization 2) → ∀ (j : ℚ) (U : ℂ), Ratio12 (x^2) B C j →
    fiber12 U j → (∀ (ζ V : ℂ), standard ζ → fiber12 V j → ¬RationalPoint ζ V) →
    Admits B C (outer12 C U) (Fees.fee (prof p)) (test p)

theorem read (s : Source) : OuterPQ := by
  intro p x B C hp hb hc hd hel j U hj hu hall
  have h := s p x B C hp hb hc hd hel j U hj hu hall
  refine realize h ?_
  intro q hq i g e ht
  unfold test at ht
  unfold pairPay
  split at ht
  · subst q
    exact at2 hel ht
  split at ht
  · subst q;exact at3 ht
  · exact at0 hq ‹q≠2› ‹q≠3› ht

end FC.Fibre.Test.PQ
#print axioms FC.Fibre.Test.PQ.read
