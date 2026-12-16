import GainSix
import Costs
import Height23

/-! Lower bounds for the six-point D cover, in two base cases.
Each extra order adds (1/2,1/2) to the contact data. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FC.Local6
open Gain Real

def f2 : Profile := [(1,2,true)]

def start (k q : ℕ) : ℝ :=
  if k=17 then
    if q=2 then value (short f2 (19/2) (15/2) 6.335)
    else if q=3 then value (short f2 7 6 4.726) + 1/2
    else value (short f2 (17/2) (15/2) 5.758)
  else
    if q=2 then value (short f2 (15/2) (11/2) 4.931)
    else if q=3 then value (short f2 5 4 3.342) + 1/2
    else value (short f2 (13/2) (11/2) 4.381)

def inc := value (short f2 (1/2) (1/2) 0.341)
def rate (k : ℕ) : ℝ := if k=17 then 0.17730 else 0.17400

def localGain (k q m : ℕ) : ℝ :=
  if m=0 then (if q=3 then -(1/4) else 0)
  else start k q + ((m:ℝ)-k)*inc

theorem initial {k : ℕ} (hk : k=13 ∨ k=17) (q : ℕ) :
    rate k*k ≤ start k q + (if q=3 then 1/4 else 0) := by
  rcases hk with rfl|rfl <;> simp only [start,rate,f2,show (13:ℕ)≠17 by decide,ite_true,ite_false] <;>
    split_ifs <;> norm_num only [Nat.cast_ofNat] <;>
    linarith only [checkSixRegular,checkSixTwo,checkSixThree,checkThirteen,checkThirteenTwo,
      checkThirteenThree]

theorem local_bound {k q m : ℕ} (hk : k=13 ∨ k=17) (hm : m=0 ∨ k≤m) :
    rate k*m ≤ localGain k q m + (if q=3 then 1/4 else 0) := by
  by_cases h : m=0
  · subst m
    simp only [localGain,ite_true,Nat.cast_zero,mul_zero]
    split <;> norm_num
  have hmk : (k:ℝ) ≤ m := by exact_mod_cast hm.resolve_left h
  have hi : rate k < inc := by
    have a : 0.18213 < inc := checkSixIncrement
    unfold rate; split <;> linarith only [a]
  simp only [localGain,h,ite_false]
  nlinarith only [initial hk q,mul_nonneg (sub_nonneg.mpr hmk) (sub_nonneg.mpr hi.le)]

/-- x³=|B|/M. -/
def Surface (A B C : ℕ) (x z : ℝ) :=
  0≤x ∧ x≤1 ∧ (x^3)*(mx A B C:ℝ)=B ∧ 0<z ∧ z^3=4-2*x^3+3*x^2*z

theorem surface_le {A B C : ℕ} {x z : ℝ} (hs : Surface A B C x z) :
    log z ≤ log 2 := by
  obtain ⟨hx,hx1,_,hz,he⟩ := hs
  apply log_le_log hz
  by_contra! h
  have hi : 0<z^2+2*z+4-3*x^2 := by nlinarith
  have h1 := mul_pos (sub_pos.mpr h) hi
  have h2 := mul_nonneg (sub_nonneg.mpr hx1) (by nlinarith : 0≤2+2*x-x^2)
  linarith only [h1,h2,he]

theorem pos13 {A B C : ℕ} (hp : Primitive A B C) (hC : mx A B C=C)
    (s : Ledger C B 1 (rate 13) 0 0 (1/4) (ht A B C/6 + cost6)) : Box 92 A B C := by
  have h := s.combine (by decide)
  have he : ht A B C=lg C := by unfold ht;rw [hC]
  apply ht_bound hp
  norm_num [rate] at h ⊢
  linarith only [h,he,fee6_bound,log_two_gt_d9]

theorem half13 {A B C : ℕ} (hp : Primitive A B C) (hC : mx A B C≤2*C)
    (s : Ledger C B 1 (rate 13) 0 0 (1/4) (ht A B C/6 + cost6)) : Box 116 A B C := by
  have h := s.combine (by decide)
  have he := half_log hp hC
  apply ht_bound hp
  norm_num [rate] at h ⊢
  linarith only [h,he,fee6_bound,log_two_gt_d9,log_two_lt_d9]

end FC.Local6
#print axioms FC.Local6.local_bound
#print axioms FC.Local6.surface_le
#print axioms FC.Local6.pos13
#print axioms FC.Local6.half13
