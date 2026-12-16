import Basis
import Mathlib.Data.Nat.Sqrt

/-! Exact finite power envelopes and the soundness proof of the square test. -/
set_option autoImplicit false
namespace FC

def width (b e : ℕ) := 2 ^ ((b+e-1)/e)

theorem width_ok {b e x : ℕ} (he : 0 < e) (h : x^e < 2^b) : x < width b e := by
  have hce : b ≤ (b+e-1)/e * e := by
    have ht := Nat.mod_add_div (b+e-1) e
    have hm := Nat.mod_lt (b+e-1) he
    rw [Nat.mul_comm] at ht
    omega
  by_contra! hge
  have hu := Nat.pow_le_pow_left hge e
  unfold width at hu
  rw [← Nat.pow_mul] at hu
  have hn := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hce).trans hu
  omega

def powersAt (b e : ℕ) : List ℕ :=
  (((List.range (width b e)).filter fun x => decide (2 ≤ x)).map fun x => x^e).filter
    fun v => decide (v < 2^b)

def powers (b lo hi : ℕ) : List ℕ :=
  1 :: (((List.range b).filter fun e => decide (lo ≤ e ∧ e ≤ hi)).flatMap
     fun e => powersAt b e)

theorem mem_powers {b lo hi x e : ℕ} (hl : 0 < lo) (h : lo ≤ e)
    (hh : hi=b ∨ e ≤ hi) (hx : 0 < x^e) (hb : x^e < 2^b) : x^e ∈ powers b lo hi := by
  by_cases h1 : x=1
  · simp [h1,powers]
  have h2 : 2 ≤ x := by
    by_cases h0 : x=0
    · rw [h0,zero_pow (by omega : e≠0)] at hx
      omega
    omega
  have he : e < b := by
    by_contra! he'
    have hle := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he').trans
      (Nat.pow_le_pow_left h2 e)
    omega
  apply List.mem_cons.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨e, List.mem_filter.mpr ⟨List.mem_range.mpr he,decide_eq_true (by omega)⟩,?_⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨x,?_,rfl⟩,decide_eq_true hb⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (width_ok (by omega) hb),decide_eq_true h2⟩

def nonsquare (n : ℕ) : Bool := decide (n=0 ∨ n.sqrt^2 ≠ n)

theorem not_square {x n : ℕ} (h : nonsquare n = true) (hx : 0<x^2) (he : n=x^2) :
    False := by
  subst n
  have hh : x^2 = 0 ∨ (x^2).sqrt^2≠x^2 := of_decide_eq_true h
  rw [Nat.sqrt_eq'] at hh
  omega

def pairOK (b c : ℕ) : Bool :=
  if b.gcd c = 1 then nonsquare (b+c) && nonsquare (b-c) && nonsquare (c-b) else true

theorem pair_ok_sound {x b c : ℕ} (h : pairOK b c = true) (hp : Primitive (x^2) b c) :
    False := by
  obtain ⟨hx,_,_,_,_,hg,he⟩ := hp
  simp only [pairOK, hg, ite_true, Bool.and_eq_true] at h
  rcases he with e|e|e
  · exact not_square h.2 hx (by omega)
  · exact not_square h.1.2 hx (by omega)
  · exact not_square h.1.1 hx e

def sixes : List ℕ := (powers 53 6 53).eraseDups
def sixCheck : Bool := sixes.all fun b => sixes.all fun c => pairOK b c

theorem six_sound (checked : sixCheck=true) {p q x y z : ℕ} (hp : 6 ≤ p)
    (hq : 6 ≤ q) (h : Primitive (x^2) (y^p) (z^q))
    (box : Box 53 (x^2) (y^p) (z^q)) : False := by
  unfold Box mx at box
  have hy : y^p ∈ sixes :=
    List.mem_eraseDups.mpr (mem_powers (by decide) hp (Or.inl rfl) h.2.1 (by omega))
  have hz : z^q ∈ sixes :=
    List.mem_eraseDups.mpr (mem_powers (by decide) hq (Or.inl rfl) h.2.2.1 (by omega))
  exact pair_ok_sound (List.all_eq_true.mp (List.all_eq_true.mp checked _ hy) _ hz) h

end FC
#print axioms FC.mem_powers
#print axioms FC.six_sound
