import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/- General bit-level replication and intersection. A row has width W,
   bit i+W*j denotes column i and row j. No primality is used here. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SFC5.Bits
variable {a i j p n m w k r z : ℕ}

def bit (i : ℕ) := (1:ℕ) <<< i
def clip (a n : ℕ) := a &&& (bit n-1)

theorem bit_iff : (bit i).testBit j = true ↔ i=j := by
  simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem clip_iff : (clip a n).testBit i = true ↔ a.testBit i=true ∧ i<n := by
  simp [clip,bit,Nat.shiftLeft_eq,and_comm]

def pool (f : ℕ → ℕ) : ℕ → ℕ
| 0 => 0
| n+1 => f n ||| pool f n

theorem pool_hit {f : ℕ → ℕ} (hi : i<n) (h : (f i).testBit j = true) :
    (pool f n).testBit j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pool,Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with e|e
    · exact Or.inl (e ▸ h)
    · exact Or.inr (ih e)

def tile (a w : ℕ) : ℕ → ℕ
| 0 => a
| k+1 => let b := tile a w k; b ||| (b <<< (w*2^k))

theorem shift_hit (h : a.testBit i=true) (k : ℕ) :
    (a <<< k).testBit (i+k)=true := by simp [Nat.testBit_shiftLeft,h]

theorem tile_hit (h : a.testBit i = true) (hj : j < 2^k) :
    (tile a w k).testBit (i+w*j)=true := by
  induction k generalizing j with
  | zero =>
    have hj' : j=0 := by simp at hj;omega
    simp [tile,hj',h]
  | succ k ih =>
    rw [tile,Nat.testBit_or,Bool.or_eq_true]
    by_cases hv : j < 2^k
    · exact Or.inl (ih hv)
    right
    rw [pow_succ] at hj
    have hh := ih (j:=j-2^k) (by omega)
    have he : i+w*j=i+w*(j-2^k)+w*2^k := by
      rw [add_assoc,←mul_add,Nat.sub_add_cancel (by omega)]
    rw [he]
    exact shift_hit hh _

theorem tile_bit (h : (tile 1 w k).testBit i=true) : ∃ j, i=w*j := by
  induction k generalizing i with
  | zero =>
    rw [tile,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨0,by simp [h]⟩
  | succ k ih =>
    rw [tile,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h|⟨he,h⟩
    · exact ih h
    obtain ⟨j,hj⟩ := ih h
    refine ⟨j+2^k,?_⟩
    rw [mul_add,←hj,Nat.sub_add_cancel he]

def ticks (start step count : ℕ) : ℕ :=
  clip (tile 1 step (count.log2+1)) (step*count) <<< start

theorem ticks_hit (h : (ticks a w n).testBit i=true) : ∃ j<n, i=a+w*j := by
  rw [ticks,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,clip_iff] at h
  obtain ⟨j,hj⟩ := tile_bit h.2.1
  exact ⟨j,lt_of_mul_lt_mul_left (hj ▸ h.2.2 : w*j<w*n) (Nat.zero_le w),by omega⟩

def strip (row : ℕ → ℕ) (p w : ℕ) : ℕ :=
  pool (fun y => clip (tile (row y) p ((w/p).log2+1)) w <<< (w*y)) p

def grid (row : ℕ → ℕ) (p w height : ℕ) : ℕ :=
  tile (strip row p w) (w*p) ((height/p).log2+1)

theorem grid_hit {row : ℕ → ℕ} (hp : 0<p) (hi : i<w) (hj : j<n)
    (h : (row (j%p)).testBit (i%p)=true) : (grid row p w n).testBit (i+w*j)=true := by
  have he : (tile (row (j%p)) p ((w/p).log2+1)).testBit i=true := by
    have hi' : i/p < 2^((w/p).log2+1) :=
      (Nat.div_le_div_right hi.le).trans_lt Nat.lt_log2_self
    have hh := tile_hit (w:=p) h hi'
    rwa [Nat.mod_add_div] at hh
  have hs : (strip row p w).testBit (i+w*(j%p))=true := by
    apply pool_hit (i:=j%p) (Nat.mod_lt _ hp)
    exact shift_hit (clip_iff.mpr ⟨he,hi⟩) _
  have hj' : j/p < 2^((n/p).log2+1) :=
    (Nat.div_le_div_right hj.le).trans_lt Nat.lt_log2_self
  have hh := tile_hit (w:=w*p) hs hj'
  rw [add_assoc,mul_assoc,←mul_add,Nat.mod_add_div] at hh
  exact hh

end SFC5.Bits
#print axioms SFC5.Bits.grid_hit
#print axioms SFC5.Bits.ticks_hit
