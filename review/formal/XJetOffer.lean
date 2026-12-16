import XJetContent
import CoverIntegral
import PositiveGainZero

/-! Reuse the two regular flags and the ramified three-adic table.
At two the base row has zero weight. The positive part then comes
from the increment row, once per extra order above three. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.X
open Gain Cubic Local24

def dyad : Duo := ⟨⟨1,0,0⟩,⟨1,0,0⟩⟩
def initial (q : ℕ) := if q=2 then dyad else if q=3 then three24 else regular24
def pay (q : ℕ) (a : ℝ) : Pay := (initial q).read step24 f (a-3) (e₃ q/2)
def offRate (q : ℕ) : ℝ := if q=2 then 1/6 else if q=3 then -(5/36) else 0
def ask (q : ℕ) (a : ℝ) (k : Index) :=
  if k.1 then e₂ q/6+pay q a k.2.1 else offRate q

theorem sum_ask (q : ℕ) (a : ℝ) :
    (∑ k,ask q a k)=12*((e₂ q/6+blend (pay q a)+offRate q)/2) := by
  simp [Index,PairIdx,Fintype.sum_prod_type,ask,blend]
  ring

theorem dyad_le {t : ℝ} (ht : 0≤t) : t*inc≤blend (dyad.read step24 f t) := by
  have h : avg (short f 1 0 0) (long f 1 0 0) + t*inc ≤ blend (dyad.read step24 f t) :=
    Duo.regular (a:=dyad) (b:=step24) (P:=f)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by norm_num [Admissible,f]) (by decide +kernel) ht
  rw [show avg (short f 1 0 0) (long f 1 0 0)=0 by simp [avg,short,long,charge,value],
    zero_add] at h
  exact h

theorem offer {q a : ℕ} (n b : ℕ) (ha : 3+e₂ q≤(a:ℝ)) :
    12*lowerX n q a b ≤ ∑ k,ask q a k := by
  have h₀ : (3:ℝ)≤a := by
    unfold e₂ Octic.e at ha;split at ha <;> linarith
  have ht : 0≤(a:ℝ)-3 := by linarith
  have ha' : 3≤a := by exact_mod_cast h₀
  have i : 0.23255 < inc := checkFinc24
  have h' := mul_le_mul_of_nonneg_left i.le ht
  rw [sum_ask]
  by_cases h₂ : q=2
  · subst q
    norm_num [lowerX,twoX,show a≠0 by omega,show a≠1 by omega,e₂,Octic.e,pay,initial,e₃,offRate]
    linarith only [dyad_le ht,h',ht]
  by_cases h₃ : q=3
  · subst q
    have j : 0.50707<g₃ := checkF3_6
    norm_num [lowerX,e₂,Octic.e,pay,initial,e₃,offRate]
    linarith only [three24_le ht,h',ht,j]
  have j : 0.60058<g₀ := checkF6
  norm_num [lowerX,h₂,h₃,show a≠0 by omega,e₂,Octic.e,pay,initial,e₃,offRate]
  linarith only [regular24_le ht,h',ht,j]

end FC.Fibre.X
#print axioms FC.Fibre.X.offer
