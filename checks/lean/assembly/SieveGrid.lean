import SieveMask
import SieveBits

/- One period of each horizontal row, repeated in both coordinates.
   A slope may be missing only after a checked modular calculation. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
namespace SFC5.Sieve
open Bits
variable {p m X H i j : ℕ}

def row (X p m y : ℕ) : ℕ :=
  if y=0 then
    if m.testBit p then bit p-1 else bit (X%p)
  else
    pool (fun z => if m.testBit z then bit ((X+z*y)%p) else 0) p

theorem row_hit [Fact p.Prime] {x y : ZMod p} (hi : (i:ZMod p)=x+X)
    (hj : (j:ZMod p)=y) (hg : good m x y) :
    (row X p m (j%p)).testBit (i%p)=true := by
  have hj' : j%p=y.val := (ZMod.val_natCast p j).symm.trans (congrArg ZMod.val hj)
  rw [row,hj']
  by_cases hy : y=0
  · rw [hy,ZMod.val_zero,ite_eq_left (show (0:ℕ)=0 from rfl)]
    by_cases hv : m.testBit p=true
    · rw [ite_eq_left hv]
      simpa only [bit,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq] using Nat.mod_lt i (NeZero.pos p)
    rw [ite_eq_right hv,bit_iff]
    have hx : x=0 := by
      rcases hg with h|h
      · exact h.1
      · simp only [dir,hy,ite_true] at h
        exact (hv h).elim
    rw [hx,zero_add] at hi
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hi.symm
  · have h0 : y.val ≠ 0 := by
      intro h
      apply hy
      rw [←ZMod.natCast_zmod_val y,h,Nat.cast_zero]
    rw [ite_eq_right h0]
    have hm := hg.resolve_left (fun h => hy h.2)
    rw [dir,ite_eq_right hy] at hm
    apply pool_hit (i:=(x*y⁻¹).val) (x*y⁻¹).val_lt
    rw [ite_eq_left hm,bit_iff]
    have he : ((↑(X+(x*y⁻¹).val*y.val):ZMod p)) = (i:ZMod p) := by
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
        mul_assoc,inv_mul_cancel₀ hy,mul_one,hi,add_comm]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val he

theorem good_neg [Fact p.Prime] {x y : ZMod p} (hg : good m x y) : good m (-x) (-y) := by
  by_cases h : x=0 ∧ y=0
  · exact Or.inl ⟨by simp [h.1],by simp [h.2]⟩
  apply transfer (hg.resolve_left h)
  · by_contra! hc;exact h hc
  · ring

def width (X : ℕ) := 2*X+1

def region (X H : ℕ) : List (ℕ × ℕ) → ℕ
| [] => bit (width X*H)-1
| (p,m)::l => grid (row X p m) p (width X) H &&& region X H l

theorem keep {l : List (ℕ × ℕ)} (hi : i<width X) (hj : j<H)
    (h : ∀ w∈l, 0<w.1 ∧ (row X w.1 w.2 (j%w.1)).testBit (i%w.1)=true) :
    (region X H l).testBit (i+width X*j)=true := by
  induction l with
  | nil =>
    simp only [region,bit,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    have ht := Nat.mul_le_mul_left (width X) hj
    rw [Nat.mul_succ] at ht
    omega
  | cons w l ih =>
    rcases w with ⟨p,m⟩
    have hh := h (p,m) (by simp)
    rw [region,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨grid_hit hh.1 hi hj hh.2,ih (fun w hw => h w (List.mem_cons_of_mem _ hw))⟩

end SFC5.Sieve
#print axioms SFC5.Sieve.row_hit
#print axioms SFC5.Sieve.keep
