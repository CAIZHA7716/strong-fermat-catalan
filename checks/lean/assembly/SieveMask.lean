import SievePolys
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/- A candidate sets a bit of a direction mask, either finite x/y or
   the index p for the point at infinity. Double zero is always allowed.
   An external program may propose any masks. Every missing direction
   has to pass the exhaustive univariate tests below in the kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace SFC5.Sieve
open Elim

def allLt (f : ℕ → Bool) : ℕ → Bool
| 0 => true
| n+1 => f n && allLt f n

theorem allLt_ok {f : ℕ → Bool} {n : ℕ} (h : allLt f n = true)
    (i : ℕ) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allLt,Bool.and_eq_true] at h
    by_cases e : i=n
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

variable {p m : ℕ}
def allZ (p : ℕ) (f : ZMod p → Bool) : Bool := allLt (fun i => f i) p

theorem allZ_ok [NeZero p] {f : ZMod p → Bool} (h : allZ p f = true)
    (z : ZMod p) : f z = true := by
  have ht := allLt_ok (f:=fun i => f i) h z.val z.val_lt
  rwa [ZMod.natCast_zmod_val] at ht

def dir (x y : ZMod p) : ℕ := if y=0 then p else (x*y⁻¹).val

def good (m : ℕ) (x y : ZMod p) : Prop :=
  (x=0 ∧ y=0) ∨ m.testBit (dir x y)=true

def check0 (p m : ℕ) : Bool :=
  m.testBit 0 && allZ p (fun z =>
    m.testBit (dir 2 (1+5*z)) || allZ p (fun b => decide (f0 z b ≠ 0)))
def check1 (p m : ℕ) : Bool :=
  (m.testBit (dir (-1 : ZMod p) 5) || allZ p (fun r => decide (fInf r ≠ 0))) &&
  allZ p (fun u =>
    m.testBit (dir (6-u) (5*(u+2))) || allZ p (fun r =>
      decide (f1 u r ≠ 0) || decide (u+4=0 ∧ r+1=0)))

def check (j : Bool) (p m : ℕ) : Bool := if j then check1 p m else check0 p m

theorem zero_ok (h : check0 p m = true) : m.testBit 0=true := (Bool.and_eq_true _ _ |>.mp h).1

theorem chart0_ok [NeZero p] (h : check0 p m = true)
    {z b : ZMod p} (hr : f0 z b=0) : m.testBit (dir 2 (1+5*z))=true := by
  rw [check0,Bool.and_eq_true] at h
  have hh := allZ_ok h.2 z
  rw [Bool.or_eq_true] at hh
  exact hh.resolve_right (fun e => of_decide_eq_true (allZ_ok e b) hr)

theorem chart1_ok [NeZero p] (h : check1 p m = true)
    {u r : ZMod p} (hr : f1 u r=0 ∧ ¬(u+4=0 ∧ r+1=0)) :
    m.testBit (dir (6-u) (5*(u+2)))=true := by
  rw [check1,Bool.and_eq_true] at h
  have hh := allZ_ok h.2 u
  rw [Bool.or_eq_true] at hh
  apply hh.resolve_right
  intro e
  have hf := allZ_ok e r
  rw [Bool.or_eq_true] at hf
  rcases hf with hf|hf
  · exact of_decide_eq_true hf hr.1
  · exact hr.2 (of_decide_eq_true hf)

theorem inf_ok [NeZero p] (h : check1 p m = true) {r : ZMod p} (hr : fInf r=0) :
    m.testBit (dir (-1 : ZMod p) 5)=true := by
  rw [check1,Bool.and_eq_true,Bool.or_eq_true] at h
  exact h.1.resolve_right (fun e => of_decide_eq_true (allZ_ok e r) hr)

theorem transfer [Fact p.Prime] {x y a b : ZMod p} (h : m.testBit (dir a b)=true)
    (hn : a≠0 ∨ b≠0) (he : x*b=y*a) : good m x y := by
  by_cases h0 : x=0 ∧ y=0
  · exact Or.inl h0
  right
  have hz : y=0 ↔ b=0 := by
    constructor
    · intro hy
      rw [hy,zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_left (fun hx => h0 ⟨hx,hy⟩)
    · intro hb
      rw [hb,mul_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_right (hn.resolve_right (not_not.mpr hb))
  unfold dir at h ⊢
  by_cases e : b=0
  · rw [ite_eq_left (hz.mpr e)]
    rwa [ite_eq_left e] at h
  · rw [ite_eq_right ((not_congr hz).mpr e)]
    rw [ite_eq_right e] at h
    have hh : x*y⁻¹=a*b⁻¹ := by
      rw [← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff ((not_congr hz).mpr e) e]
      exact he.trans (mul_comm _ _)
    rwa [hh]

end SFC5.Sieve
#print axioms SFC5.Sieve.transfer
