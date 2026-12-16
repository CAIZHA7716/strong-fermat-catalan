import ATGMarkPairing
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The absolute discount times the two unequal-slot contacts gives log(q)/q^max(i,j). The scalar quadratic form is exactly the sum over pairs counted at the later slot. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Finset Real

variable {q : ℝ} {N : ℕ}

def freq (q : ℝ) (s : ℕ) := q^s
def orbit (q : ℝ) (N : ℕ) (f : ℝ → ℝ) (u : ℝ) (i : Fin (N+1)) := f (q^i.val*u)

def contact (q : ℝ) (i j : ℕ) :=
    if i=j then 0 else q^i/q^(max i j)

def orbitContact (hq : 1<q) (N : ℕ) : Contact (Fin (N+1)) where
  d := fun i => log q/q^i.val
  c := fun i j => contact q i.val j.val
  self := fun i => by simp [contact]
  pair := by
    intro i j
    by_cases he : i.val=j.val
    · rw [he]
    have hp : 0<q := by linarith
    simp only [contact,he,Ne.symm he,ite_false,max_comm j.val i.val]
    field_simp

theorem contact_left (hq : 1<q) {i j : ℕ} (h : j < i) : contact q i j=1 := by
  rw [contact,ite_eq_right h.ne',max_eq_left h.le,div_self (pow_ne_zero _ (by linarith))]

theorem earlier (hq : 1<q) (N : ℕ) (a : Fin (N+1) → ℝ) :
    (orbitContact hq N).scalar a =
      ∑ i, (log q/q^i.val)*a i*∑ j, if j.val < i.val then a j else 0 := by
  let c := orbitContact hq N
  let g (i j : Fin (N+1)) := if j.val < i.val then c.d i*a i*a j else 0
  have h (i j : Fin (N+1)) :
      c.d i*a i*(c.c i j*a j)=g i j+g j i := by
    rcases lt_trichotomy j.val i.val with hh|hh|hh
    · have hc : c.c i j = 1 := contact_left hq hh
      simp only [g,hc,hh,hh.not_gt,ite_true,ite_false,one_mul,add_zero]
    · have he := Fin.ext hh
      subst j
      simp [g,c.self]
    have hc : c.c j i = 1 := contact_left hq hh
    have ht := c.pair i j
    rw [hc,mul_one] at ht
    simp only [g,hh,hh.not_gt,ite_true,ite_false,zero_add]
    linear_combination a i*a j*ht
  change c.scalar a=_
  unfold Contact.scalar Contact.pairSum Contact.depth
  have hd (i : Fin (N+1)) : log q/q^i.val=c.d i := rfl
  simp only [hd,mul_sum,h,sum_add_distrib,mul_ite,mul_zero]
  have he : (∑ i,∑ j,g j i) = ∑ i,∑ j,g i j := sum_comm
  rw [he]
  unfold g
  ring

theorem scalar_orbit (hq : 1<q) (N : ℕ) (f : ℝ → ℝ) (u : ℝ) :
    (orbitContact hq N).scalar (orbit q N f u) =
      ∑ i∈range (N+1), (log q/q^i)*f (q^i*u)*∑ j∈range i,f (q^j*u) := by
  rw [earlier,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp only [orbit]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < i.val then f (q^j*u) else 0),
    ←sum_filter,show (range (N+1)).filter (fun j => j < i.val)=range i.val by
      ext j
      simp only [mem_filter,mem_range]
      exact and_iff_right_of_imp (fun h => h.trans i.isLt)]

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.earlier
#print axioms FC.Fibre.ATG.H.Power.scalar_orbit
