import DJetActive
import PositiveGainZero
import Offers

/-! The orders above three are at least five, so the isolated columns
are sufficient even at two and three. The increment for the short
flag can now use weight .54 without a pairing restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
noncomputable section
namespace FC.Fibre.D
open Jet Gain Six FC.Uniform

def dir (l : Bool) : Test.Direction := if l then .long else .short
def first (p l : Bool) : FC.Fibre.Row :=
  if p then
    if l then ⟨2,1,0.58⟩ else ⟨1,0,0.29⟩
  else
    if l then ⟨5/2,3/2,0.80⟩ else ⟨5/2,3/2,1.05⟩
def inc (l : Bool) : FC.Fibre.Row := ⟨1,1,if l then 0.34 else 0.54⟩
def bound (p l : Bool) : ℚ :=
  if p then (if l then 0.19 else 0.07) else (if l then 0.265 else 0.65)
def step (l : Bool) : ℚ := if l then 0.107545 else 0.29349

def start (q : ℕ) := first (decide (q=3))
def length (a : ℝ) := (a-5)/2
def weight (q : ℕ) (a : ℝ) (l : Bool) := (start q l).wt+length a*(inc l).wt
def target (q M : ℕ) (l : Bool) : ℝ :=
  (if l then rateD 0.05112 0.107545 M else rateD 0.12199 0.29349 M) -
    (if q=2 then (1:ℝ)/39 else 0) - (if q=3 then (7:ℝ)/78 else 0)

theorem first_ok (p l : Bool) : (first p l).ok := by
  cases p <;> cases l <;> decide +kernel

theorem inc_ok (l : Bool) : (inc l).step := by cases l <;> decide +kernel

theorem checked (p l : Bool) :
    (bound p l:ℝ) < value ((first p l).term d5 (Test.factor (dir l))) :=
  single (by cases p <;> cases l <;> decide +kernel)

theorem checked_inc (l : Bool) :
    (step l:ℝ) < value ((inc l).term d5 (Test.factor (dir l))) :=
  single (by cases l <;> decide +kernel)

variable {q M : ℕ} {l : Bool} {a : ℝ}

theorem rows (q : ℕ) (l : Bool) (ha : 5≤a) :
    ((start q l).contact:ℝ)+length a*(inc l).contact≤depth q a l ∧
    ((start q l).deriv:ℝ)+length a*(inc l).deriv=slope q a l ∧
    0≤((start q l).contact:ℝ)+length a*(inc l).contact ∧
    ((start q l).deriv:ℝ)+length a*(inc l).deriv≤(start q l).contact+length a*(inc l).contact ∧
    0≤weight q a l := by
  have he := (e2bounds q).1
  cases l <;> by_cases h3 : q=3
  all_goals by_cases h2 : q=2
  all_goals
    norm_num [start,first,inc,length,depth,slope,weight,e₂,h3,h2] at he ⊢
    (first | omega | (repeat' apply And.intro) <;> linarith)

theorem rate (q : ℕ) (l : Bool) (hm : 5≤M) :
    target q M l ≤ feeAt (e₃ q) l+
      (start q l).read (inc l) d5 (Test.factor (dir l)) (length M) := by
  have hm' : (5:ℝ)≤M := by exact_mod_cast hm
  have ht : 0≤length M := by unfold length;linarith
  have hf : 0<Test.factor (dir l) := by cases l <;> decide +kernel
  have hw := FC.Fibre.Row.bound (first_ok (decide (q=3)) l) (inc_ok l)
    (P:=d5) (by norm_num [Gain.Admissible,d5]) (by decide +kernel) hf ht
  have hh := add_le_add (checked (decide (q=3)) l).le
    (mul_le_mul_of_nonneg_left (checked_inc l).le ht)
  refine le_trans ?_ (add_le_add_right (hh.trans hw) _)
  have he : M≠0 := by omega
  have he' : M≠3 := by omega
  cases l <;> by_cases h₃ : q=3 <;> by_cases h₂ : q=2 <;>
    norm_num [target,rateD,bound,step,feeAt,e₃,length,he,he',h₃,h₂] <;> first | omega | linarith

end FC.Fibre.D
#print axioms FC.Fibre.D.checked_inc
#print axioms FC.Fibre.D.rate
