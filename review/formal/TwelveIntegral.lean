import Offers
import Profiles

/-! All five fixed profiles in the twelve-mark calculation. The
exceptional dyadic plan uses a two-frequency estimate at the prime 2.
The per-place inputs at positive weight are integrals. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace FC.Fibre.PQ
open Gain Real Refined Local12 Local12.Plan

def profile : Plan → Profile
  | dyadic => d4
  | seven => w
  | _ => f
def init : Plan → Duo
  | five => ⟨⟨5/2,3/2,1.105⟩,⟨5/2,3/2,0.806⟩⟩
  | dyadic => ⟨⟨5/2,3/2,1.111⟩,⟨5/2,3/2,0.844⟩⟩
  | six => ⟨⟨3,2,1.364⟩,⟨3,2,1.037⟩⟩
  | seven => ⟨⟨7/2,5/2,1.661⟩,⟨7/2,5/2,1.113⟩⟩
  | nine => ⟨⟨9/2,7/2,2.116⟩,⟨9/2,7/2,1.608⟩⟩
def ram : Plan → Duo
  | five => ⟨⟨1,0,0⟩,⟨2,1,0.537⟩⟩
  | dyadic => ⟨⟨1,0,0.329⟩,⟨2,1,0.616⟩⟩
  | six => ⟨⟨3/2,1/2,0.465⟩,⟨5/2,3/2,0.806⟩⟩
  | seven => ⟨⟨2,1,0.736⟩,⟨3,2,0.922⟩⟩
  | nine => ⟨⟨3,2,1.364⟩,⟨4,3,1.419⟩⟩
def delta : Plan → Duo
  | dyadic => ⟨⟨1/2,1/2,0.287⟩,⟨1/2,1/2,0.190⟩⟩
  | seven => ⟨⟨1,1,0.495⟩,⟨1,1,0.376⟩⟩
  | _ => ⟨⟨1/2,1/2,0.241⟩,⟨1/2,1/2,0.183⟩⟩
def scale (p : Plan) (t : ℝ) : ℝ := if p=seven then t/2 else t
def odd₇ (p : Plan) : Duo :=
  if p=seven then ⟨⟨7/2,3/2,1.135⟩,⟨7/2,3/2,0.850⟩⟩
  else ⟨⟨7/2,3/2,1.385⟩,⟨7/2,3/2,0.806⟩⟩
def odd₉ (p : Plan) : Duo :=
  if p=seven then ⟨⟨9/2,5/2,1.839⟩,⟨9/2,5/2,1.262⟩⟩
  else ⟨⟨9/2,5/2,1.944⟩,⟨9/2,5/2,1.343⟩⟩

def run (p : Plan) (a : Duo) (t : ℝ) (δ : ℝ := 0) :=
  a.read (delta p) (profile p) (scale p t) δ
def base (p : Plan) (a : Duo) (δ : ℝ := 0) := a.rate (profile p) δ

theorem cost_inc (p : Plan) (t : ℝ) :
    t*inc p = (scale p t)*base p (delta p) := by
  cases p <;> simp only [inc,scale,base,delta,profile,Duo.rate,Row.term,short,long,
    Gain.avg,zero_add,reduceCtorEq,ite_true,ite_false]; ring

theorem apply_row (p : Plan) (a : Duo) (δ : ℝ) {t : ℝ}
    (h : 0≤t) (hs : a.s.ok) (hl : a.l.ok) :
    base p a δ + t*inc p ≤ blend (run p a t δ) := by
  rw [cost_inc]
  apply Duo.bound hs hl
  · cases p <;> decide +kernel
  · cases p <;> decide +kernel
  · cases p <;> norm_num [profile,Admissible,f,w,d4]
  · cases p <;> decide +kernel
  · norm_num
  · norm_num
  · unfold scale;split <;> linarith only [h]

def measure (p : Plan) (b : ℕ) := run p (init p) ((b:ℝ)-start p)
def measure₃ (p : Plan) (b : ℕ) := run p (ram p) ((b:ℝ)-start p) (1/2)
def measure₂ (p : Plan) (b : ℕ) : Pay :=
  if p=dyadic then flat (2/5)
  else if b%2=0 then measure p b
  else if b=7 then run p (odd₇ p) 0
  else run p (odd₉ p) ((b:ℝ)-9)

theorem start_le (p : Plan) {b : ℕ} (hb : start p≤b) :
    line p (regular p) b ≤ blend (measure p b) := by
  have e : regular p = base p (init p) := by
    cases p <;> simp only [regular,base,init,profile,Duo.rate,zero_add,avg,Row.term,short,long]
  rw [e]
  exact apply_row p _ _ (sub_nonneg.mpr (by exact_mod_cast hb))
    (by cases p <;> decide +kernel) (by cases p <;> decide +kernel)

theorem three_le (p : Plan) {b : ℕ} (hb : start p≤b) :
    line p (three p) b ≤ blend (measure₃ p b) := by
  have e : three p = base p (ram p) (1/2) := by cases p <;> rfl
  rw [e]
  exact apply_row p _ _ (sub_nonneg.mpr (by exact_mod_cast hb))
    (by cases p <;> decide +kernel) (by cases p <;> decide +kernel)

theorem odd7_le (p : Plan) (hp : p≠dyadic) :
    odd7 p ≤ blend (run p (odd₇ p) 0) := by
  have e : odd7 p = base p (odd₇ p) := by
    cases p <;> simp [odd7,base,odd₇,profile,Duo.rate,avg,Row.term,short,long] at hp ⊢
  have h := apply_row p (odd₇ p) 0 (t:=0) le_rfl
    (by cases p <;> decide +kernel) (by cases p <;> decide +kernel)
  simpa only [e,zero_mul,add_zero] using h

theorem odd9_le (p : Plan) (hp : p≠dyadic) {t : ℝ} (ht : 0≤t) :
    odd9 p+t*inc p ≤ blend (run p (odd₉ p) t) := by
  have e : odd9 p = base p (odd₉ p) := by
    cases p <;> simp [odd9,base,odd₉,profile,Duo.rate,avg,Row.term,short,long] at hp ⊢
  rw [e]
  exact apply_row p _ _ ht (by cases p <;> decide +kernel) (by cases p <;> decide +kernel)

theorem two_le (p : Plan) {b : ℕ} (hb : start p≤b) (he : eligible p b) :
    active2 p b ≤ blend (measure₂ p b) := by
  unfold active2 measure₂
  split
  · norm_num
  next hd =>
    split
    · exact start_le p hb
    split
    · exact odd7_le p hd
    · have h9 : 9≤b := by cases p <;> simp [eligible,start] at * <;> omega
      exact odd9_le p hd (sub_nonneg.mpr (by exact_mod_cast h9))

def ask (p : Plan) (q b c : ℕ) : Pay :=
  if b=0 then
    if q=2 then flat (-loss₂ p c)
    else if q=3 then flat (-loss₃ p c) else flat (-loss₀ p c)
  else if q=2 then measure₂ p b
  else if q=3 then measure₃ p b else measure p b

theorem ask_bound (p : Plan) {q b c : ℕ} (hb : b=0 ∨ start p≤b)
    (he : q=2 → eligible p b) : localGain p q b c ≤ blend (ask p q b c) := by
  unfold ask localGain
  split
  · split_ifs <;> simp
  next hz =>
    have h := hb.resolve_left hz
    split
    · exact two_le p h (he ‹_›)
    split
    · exact three_le p h
    · exact start_le p h

def arch (A B C : ℕ) (z : ℝ) := ht A B C/12 + log z/2 + log 3/4
def Twelve (p : Plan) (A B C : ℕ) :=
  ∃ z, Surface (τ A B C) z ∧
    Realized B C (arch A B C z) (Fees.fee (prof p)) (fun q b c => pairPay 6 (ask p q b c))

theorem toD12 {p : Plan} {A B C : ℕ} (hb : Orders (start p) B)
    (he : eligible p (B.factorization 2)) (h : Twelve p A B C) : D12 p A B C := by
  obtain ⟨z,hz,h⟩ := h
  refine ⟨z,hz,assemble h ?_⟩
  intro q _
  rw [sum_pair]
  exact mul_le_mul_of_nonneg_left (ask_bound p (hb q) (fun h => by subst q;exact he))
    (by positivity)

end FC.Fibre.PQ
#print axioms FC.Fibre.PQ.toD12
