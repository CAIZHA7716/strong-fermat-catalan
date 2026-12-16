import GainTable
import Scale24

/-! From the branchwise 24-point estimates to the uniform prime ledger.
The local analytic estimates for each root cluster are still external.
All weights below refer to the uncorrected log prime as unit.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FC.Local24
open Gain

def inc := avg (short f 1 1 0.482) (long f 1 1 0.366)
def g₀ := avg (short f 3 2 1.364) (long f 3 2 1.037)
def g₂ := avg (short f 2 1 0.835) (long f 2 1 0.537)
def g₃ := at3 (short f (3/2) (1/2) 0.465) (long f (5/2) (3/2) 0.806)
def loss2 (h : ℝ) := max 0 (h/2-1/3)
def loss3 (h : ℝ) := 5*h/18+max 0 ((2*h-1)/9)

/-- When the denominator is even the two pole depths of U or 1/U are
(c-6)/18 and (c-6)/6. There are 18 and 6 marks, respectively. -/
def pole2 (m : ℝ) :=
  (3*loss2 (max 0 (2-(m-6)/18)) + loss2 (max 0 (2-(m-6)/6)))/4

theorem pole2_bounds {m : ℝ} (hm : 13≤m) : pole2 m ≤ 3/8 := by
  have h1 : max 0 (2-(m-6)/18) ≤ 29/18 := max_le (by norm_num) (by linarith)
  have h2 : max 0 (2-(m-6)/6) ≤ 5/6 := max_le (by norm_num) (by linarith)
  have h3 : loss2 (max 0 (2-(m-6)/18)) ≤ 17/36 :=
    max_le (by norm_num) (by linarith only [h1])
  have h4 : loss2 (max 0 (2-(m-6)/6)) ≤ 1/12 :=
    max_le (by norm_num) (by linarith only [h2])
  unfold pole2
  linarith only [h3,h4]

theorem pole_cases :
    pole2 13 - 1/4 = 1/8 ∧ pole2 17 - 1/4 = 1/48 ∧ pole2 18 - 1/4 = 0 ∧
    (1:ℝ)/6 < pole2 17 := by norm_num [pole2,loss2]

def twoRaw (b c : ℕ) : ℝ :=
  if b=0 then
    if c=0 then -loss2 1 else -pole2 c
  else if b=3 then -loss2 (1/2)
  else if b=6 then g₂
  else (g₀+((b:ℝ)-7)*inc)/4+3*g₂/4

def atTwo (b c : ℕ) : ℝ := twoRaw b c + Mahler.credit c

def atThree (b : ℕ) : ℝ :=
  if b=0 then
    min (-loss3 (5/4)) (-(loss3 (1/2)+3*loss3 (7/6))/4)
  else (g₃+((b:ℝ)-3)*inc)/4-3*loss3 (7/6)/4

def ordinary (b c : ℕ) : ℝ :=
  if b=0 then
    if c=0 then 0 else -(3/8)*max 0 (1-(c:ℝ)/18)
  else (g₀+((b:ℝ)-3)*inc)/4

def localGain (q b c : ℕ) : ℝ :=
  if q=2 then atTwo b c else if q=3 then atThree b else ordinary b c

def rawGain (q b c : ℕ) : ℝ :=
  if q=2 then twoRaw b c else if q=3 then atThree b else ordinary b c

theorem adjust (q b c : ℕ) :
    localGain q b c = rawGain q b c + (if q=2 then Mahler.credit c else 0) := by
  by_cases h : q=2 <;> simp [h,localGain,rawGain,atTwo]

theorem regular (x : ℝ) (hx : 3 ≤ x) : 0.200192*x ≤ g₀+(x-3)*inc := by
  have i : 0.23255 < inc := checkFinc24
  have a : 0.60058 < g₀ := checkF6
  nlinarith only [a,hx,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr i.le)]

theorem two_large {b c : ℕ} (hb : 3 ∣ b) (hc : c=0 ∨ 13≤c) :
    0.050048*(b:ℝ) ≤ atTwo b c+1/6 := by
  have hc0 : 0 ≤ Mahler.credit c := by unfold Mahler.credit;split <;> norm_num
  unfold atTwo twoRaw
  split
  · next h =>
      subst b
      rcases hc with rfl|hc
      · norm_num [loss2,Mahler.credit]
      have hc' : (13:ℝ) ≤ c := by exact_mod_cast hc
      simp only [Mahler.credit,show c≠0 by omega,ite_false,Nat.cast_zero,mul_zero]
      linarith only [pole2_bounds hc']
  · next h =>
      split
      · next h3 => rw [h3];norm_num [loss2];linarith only [hc0]
      · next h3 =>
          have a : 0.31938 < g₂ := checkF4
          split
          · next h6 => rw [h6];norm_num;linarith
          · next h6 =>
              obtain ⟨k,hk⟩ := hb
              have h9 : (9:ℝ) ≤ b := by exact_mod_cast (show 9≤b by omega)
              have h' := regular ((b:ℝ)-4) (by linarith)
              linarith only [h',a,hc0]

theorem two {b c : ℕ} (hb : 3 ∣ b) (hc : c=0 ∨ 17≤c) :
    0.050048*(b:ℝ) ≤ atTwo b c+1/6 := two_large hb (by omega)

theorem three {b : ℕ} (hb : 3 ∣ b) :
    0.050048*(b:ℝ) ≤ atThree b+37/72 := by
  by_cases h : b=0
  · subst b; norm_num [atThree,loss3]
  have hb' : (3:ℝ) ≤ b := by exact_mod_cast Nat.le_of_dvd (by omega : 0<b) hb
  have i : 0.23255 < inc := checkFinc24
  have a : 0.50707 < g₃ := checkF3_6
  norm_num [atThree,h,loss3]
  nlinarith only [a,hb',mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr i.le)]

theorem other {b c : ℕ} (hb : 3 ∣ b) (hc : c=0 ∨ 17≤c) :
    0.050048*(b:ℝ) ≤ ordinary b c+(if c=17 then 1/48 else 0) := by
  by_cases h : b=0
  · subst b
    rcases hc with rfl|hc
    · norm_num [ordinary]
    by_cases hh : c=17
    · subst c;norm_num [ordinary]
    · have hc' : (18:ℝ) ≤ c := by exact_mod_cast (show 18≤c by omega)
      norm_num [ordinary,hh,show c≠0 by omega]
      rw [max_eq_left (by linarith)]
      norm_num
  · have hb' : (3:ℝ) ≤ b := by exact_mod_cast Nat.le_of_dvd (by omega : 0<b) hb
    simp only [ordinary,h,ite_false]
    split <;> linarith only [regular b hb']

theorem local_bound {b c : ℕ} (q : ℕ) (hb : 3 ∣ b) (hc : c=0 ∨ 17≤c) :
    (0.050048:ℝ)*b ≤ localGain q b c+(if c=17 then 1/48 else 0) +
      (if q=2 then 1/6 else 0)+(if q=3 then 37/72 else 0) := by
  have h : (0:ℝ) ≤ (if c=17 then 1/48 else 0) := by split <;> norm_num
  by_cases h2 : q=2
  · subst q;norm_num [localGain];linarith only [two hb hc,h]
  by_cases h3 : q=3
  · subst q;norm_num [localGain];linarith only [three hb,h]
  simp only [localGain,h2,h3,ite_false,add_zero]
  linarith only [other hb hc]

end FC.Local24
#print axioms FC.Local24.pole_cases
#print axioms FC.Local24.local_bound
