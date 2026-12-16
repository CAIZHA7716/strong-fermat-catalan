import GainTable
import Costs

/-!
All numerical implications of the local branches in the wide 12-point
proof. The same plan is used at every prime in a comparison. The lower
bounds for clusters and the global spectral inequality are external.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FC.Local12
open Gain

inductive Plan | five | dyadic | six | seven | nine
  deriving DecidableEq
open Plan

def start : Plan → ℕ
  | five | dyadic => 5
  | six => 6
  | seven => 7
  | nine => 9

def rate : Plan → ℝ
  | five | dyadic => 0.09274
  | six => 0.10000
  | seven => 0.10274
  | nine => 0.10918

def L₂ : Plan → ℝ
  | five | dyadic => 1/6
  | six => 0.217
  | seven => 0.222
  | nine => 0.202

def L₃ (p : Plan) : ℝ := if p=seven then 8/45 else 5/36
def μ (p : Plan) : ℝ := if p=seven then 1/15 else 1/12
def cost (p : Plan) : ℝ := if p=seven then -0.39133 else -0.31891
def prof : Plan → List Fees.Interval
  | dyadic => Fees.D4
  | seven => Fees.W
  | _ => Fees.F

def eligible : Plan → ℕ → Prop
  | dyadic, m => m=5
  | five, m => m≠5
  | _,_ => True

def regular : Plan → ℝ
  | five => avg (short f (5/2) (3/2) 1.105) (long f (5/2) (3/2) 0.806)
  | dyadic => avg (short d4 (5/2) (3/2) 1.111) (long d4 (5/2) (3/2) 0.844)
  | six => avg (short f 3 2 1.364) (long f 3 2 1.037)
  | seven => avg (short w (7/2) (5/2) 1.661) (long w (7/2) (5/2) 1.113)
  | nine => avg (short f (9/2) (7/2) 2.116) (long f (9/2) (7/2) 1.608)

def three : Plan → ℝ
  | five => at3 (short f 1 0 0) (long f 2 1 0.537)
  | dyadic => at3 (short d4 1 0 0.329) (long d4 2 1 0.616)
  | six => at3 (short f (3/2) (1/2) 0.465) (long f (5/2) (3/2) 0.806)
  | seven => at3 (short w 2 1 0.736) (long w 3 2 0.922)
  | nine => at3 (short f 3 2 1.364) (long f 4 3 1.419)

def inc : Plan → ℝ
  | dyadic => avg (short d4 (1/2) (1/2) 0.287) (long d4 (1/2) (1/2) 0.190)
  | seven => (avg (short w 1 1 0.495) (long w 1 1 0.376))/2
  | _ => avg (short f (1/2) (1/2) 0.241) (long f (1/2) (1/2) 0.183)

def odd7 (p : Plan) : ℝ :=
  if p=seven then avg (short w (7/2) (3/2) 1.135) (long w (7/2) (3/2) 0.850)
  else avg (short f (7/2) (3/2) 1.385) (long f (7/2) (3/2) 0.806)

def odd9 (p : Plan) : ℝ :=
  if p=seven then avg (short w (9/2) (5/2) 1.839) (long w (9/2) (5/2) 1.262)
  else avg (short f (9/2) (5/2) 1.944) (long f (9/2) (5/2) 1.343)

def line (p : Plan) (x : ℝ) (b : ℕ) :=
  x + ((b:ℝ)-start p)*inc p

def active2 (p : Plan) (b : ℕ) : ℝ :=
  if p=dyadic then (1/2)*min (5/4:ℝ) (min 1 (min 1 (9/4)))/(5/4)
  else if b%2=0 then line p (regular p) b
  else if b=7 then odd7 p
  else odd9 p + ((b:ℝ)-9)*inc p

theorem fees (p : Plan) : Fees.fee (prof p) ≤ cost p := by
  cases p <;> simp [prof,cost] <;> linarith only [Fees.costD4,Fees.costW,Fees.costF]

theorem positive (p : Plan) : 1/6 ≤ L₂ p ∧ 0 ≤ L₃ p ∧ 0 ≤ μ p := by
  cases p <;> norm_num [L₂,L₃,μ]

theorem base (p : Plan) : rate p*start p ≤ regular p := by
  cases p <;> norm_num only [regular,start,rate,Nat.cast_ofNat] <;>
    linarith only [checkF5,checkD4,checkF6,checkW7,checkF9]

theorem base3 (p : Plan) : rate p*start p ≤ three p + L₃ p := by
  cases p <;> simp [three,start,rate,L₃] <;>
    linarith only [checkF3_5,checkD4at3,checkF3_6,checkW3_7,checkF3_9]

theorem inc_rate (p : Plan) : rate p ≤ inc p := by
  cases p <;> simp only [rate,inc] <;>
    linarith only [checkFinc,checkWinc,checkD4inc]

theorem advance (p : Plan) {b k : ℕ} {x y : ℝ} (hb : k≤b) (hx : rate p*k ≤ x+y) :
    rate p*b ≤ x+((b:ℝ)-k)*inc p+y := by
  have h : (k:ℝ) ≤ b := by exact_mod_cast hb
  nlinarith only [hx,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (inc_rate p))]

theorem good (p : Plan) {b : ℕ} (hb : start p ≤ b) :
    rate p*b ≤ line p (regular p) b := by
  simpa only [line,add_zero] using advance (x:=regular p) (y:=0) p hb (by simpa using base p)

theorem good3 (p : Plan) {b : ℕ} (hb : start p ≤ b) :
    rate p*b ≤ line p (three p) b + L₃ p := advance p hb (base3 p)

theorem good7 (p : Plan) (hb : start p ≤ 7) :
    rate p*7 ≤ odd7 p + L₂ p := by
  cases p <;> norm_num [start] at hb <;> simp [rate,L₂,odd7] <;>
    linarith only [checkF2_7,checkW2_7]

theorem good9 (p : Plan) :
    rate p*9 ≤ odd9 p + L₂ p := by
  cases p <;> simp [rate,L₂,odd9] <;>
    linarith only [checkF2_9,checkW2_9]

theorem good2 (p : Plan) {b : ℕ} (hb : start p ≤ b) (h : eligible p b) :
    rate p*b ≤ active2 p b + L₂ p := by
  unfold active2
  by_cases hd : p=dyadic
  · subst p
    change b=5 at h
    rw [h]
    norm_num [rate,L₂]
  rw [ite_eq_right hd]
  split
  · linarith only [good p hb,(positive p).1]
  · next he =>
      split
      · next h7 => subst b; simpa only [Nat.cast_ofNat] using good7 p hb
      · next h7 =>
          have h9 : 9≤b := by cases p <;> simp [start,eligible] at hb h hd <;> omega
          simpa only [Nat.cast_ofNat] using
            (advance (x:=odd9 p) (y:=L₂ p) p h9 (by simpa using good9 p))

end FC.Local12
#print axioms FC.Local12.good2
#print axioms FC.Local12.good3
#print axioms FC.Local12.good
