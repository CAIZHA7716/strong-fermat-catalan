import Finite

/-!
Bitset primitives. All lemmas use one-sided invariants: the chosen index
of a hypothetical solution must survive, whatever the other bits are.
-/
set_option autoImplicit false
namespace FC.Bits

def pack (p : ℕ → Bool) (m : ℕ) : ℕ :=
  (List.range m).foldr (fun i v => if p i then v ||| (1 <<< i) else v) 0

theorem pack_keeps {p : ℕ → Bool} {m i : ℕ} (hi : i<m) (hp : p i=true) :
    (pack p m).testBit i = true := by
  unfold pack
  have hin := List.mem_range.mpr hi
  generalize List.range m = L at hin ⊢
  induction L with
  | nil => simp at hin
  | cons j l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hin with h | h
    · subst j
      simp [hp, Nat.testBit_or,Nat.shiftLeft_eq]
    · split
      · simp [Nat.testBit_or, ih h]
      · exact ih h

def tile (pat m : ℕ) : ℕ → ℕ
  | 0 => pat
  | n+1 =>
    let u := tile pat m n
    u ||| (u <<< (m*2^n))

theorem tile_keeps {pat m : ℕ} (n : ℕ) {i : ℕ} (hi : i < m*2^n)
    (hp : pat.testBit (i%m) = true) : (tile pat m n).testBit i = true := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero,mul_one] at hi
    rw [Nat.mod_eq_of_lt hi] at hp
    exact hp
  | succ n ih =>
    rw [tile, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : i < m*2^n
    · simp [ih h hp]
    · have hs : m*2^n ≤ i := by omega
      have hm : (i-m*2^n)%m = i%m := by
        have hd : m ∣ m*2^n := dvd_mul_right m _
        rw [← Nat.mod_mod_of_dvd (i-m*2^n) hd, ← Nat.mod_eq_sub_mod hs,
          Nat.mod_mod_of_dvd i hd]
      have hs' : i-m*2^n < m*2^n := by
        rw [pow_succ,← mul_assoc] at hi
        omega
      simp [hs,ih hs' (by rw [hm]; exact hp)]

def periodic (k m : ℕ) (p : ℕ → Bool) : ℕ :=
  tile (pack p m) m (k-m.log2)

theorem periodic_keeps {k m i : ℕ} {p : ℕ → Bool} (hm : 0 < m)
    (hi : i < 2^k) (hp : p (i%m)=true) : (periodic k m p).testBit i = true := by
  have h : 2^k ≤ m * 2^(k-m.log2) := by
    calc
      2^k ≤ (2:ℕ)^(m.log2+(k-m.log2)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2^m.log2 * 2^(k-m.log2) := Nat.pow_add _ _ _
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.log2_self_le hm.ne')
  exact tile_keeps _ (hi.trans_le h) (pack_keeps (Nat.mod_lt i hm) hp)

def full (k : ℕ) := ((1:ℕ) <<< (2^k))-1

theorem full_keeps {i k : ℕ} (hi : i < 2^k) : (full k).testBit i=true := by
  simp [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hi]

/-- Fuel exhaustion with a nonempty mask always fails. -/
def checkBits (ok : ℕ → Bool) (mask : ℕ) : ℕ → Bool
  | 0 => decide (mask=0)
  | fuel+1 =>
    if mask=0 then true else
      let j := mask.log2
      ok j && checkBits ok (mask ^^^ (1 <<< j)) fuel

theorem checked_bit {ok : ℕ → Bool} {mask fuel i : ℕ}
    (h : checkBits ok mask fuel = true) (hi : mask.testBit i = true) : ok i = true := by
  induction fuel generalizing mask with
  | zero =>
    simp [checkBits] at h
    simp [h] at hi
  | succ fuel ih =>
    have hm : mask ≠ 0 := by intro he; simp [he] at hi
    simp only [checkBits,hm, ite_false, Bool.and_eq_true] at h
    by_cases e : mask.log2=i
    · exact e ▸ h.1
    · apply ih h.2
      simp [Nat.testBit_xor,hi,Nat.shiftLeft_eq,e]

abbrev Row := ℕ × Array ℕ

def rows (mods : List ℕ) (f : ℕ → ℕ → ℕ) : List Row :=
  mods.map fun m => (m, ((List.range m).map (f m)).toArray)

def intersect (c : ℕ) (mask : ℕ) : List Row → ℕ
  | [] => mask
  | (m,t)::L =>
    if mask=0 then 0 else intersect c (mask &&& (t[c%m]?).getD 0) L

theorem intersect_keeps {f : ℕ → ℕ → ℕ} {c i mask : ℕ} {mods : List ℕ}
    (hm : mask.testBit i = true)
    (hf : ∀ m ∈ mods, 0 < m ∧ (f m (c%m)).testBit i=true) :
    (intersect c mask (rows mods f)).testBit i=true := by
  induction mods generalizing mask with
  | nil => exact hm
  | cons m l ih =>
    obtain ⟨hpos,h⟩ := hf m (by simp)
    have hne : mask≠0 := by intro e; simp [e] at hm
    simp only [rows,List.map_cons,intersect,hne,ite_false,List.getElem?_toArray,
      List.getElem?_map,List.getElem?_range (Nat.mod_lt c hpos),Option.map_some,
      Option.getD_some]
    exact ih (by rw [Nat.testBit_and,hm,h];rfl) (fun d hd => hf d (by simp [hd]))

end FC.Bits
#print axioms FC.Bits.periodic_keeps
#print axioms FC.Bits.checked_bit
#print axioms FC.Bits.intersect_keeps
