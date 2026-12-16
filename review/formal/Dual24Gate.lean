import Trace13

/-! Simultaneous filtering of all 56 possibilities in a single mask per
residue. The table at a prime dividing c imposes no restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FC.Thirteen.Dual
open CRT Trace

structure Gate where
  q : ℕ
  byResidue : Array ℕ

def all56 : ℕ := 2^56-1

def mask (t : Table) (x : ℕ) : ℕ :=
  if x=0 then all56 else
    let z := x^13 % t.q
    packB (((List.range 56).filter fun i => decide (mget t 13 z i ≠ 0)).map
      fun i => (⟨0,0,i⟩ : Packet))

def prepare (t : Table) : Gate :=
  ⟨t.q, ((List.range t.q).map (mask t)).toArray⟩

def used (g : Gate) : Bool := g.byResidue.any fun x => decide (x≠all56)
def filters (ts : List Table) := (ts.map prepare).filter used

def applyGate (c : ℤ) (g : Gate) :=
  (g.byResidue[res c g.q]?).getD all56

def screen (c : ℤ) (k : ℕ) : List Gate → ℕ
  | [] => k
  | g::gs =>
    let z := k &&& applyGate c g
    if z=0 then 0 else screen c z gs

theorem mask_keep {t : Table} {c : ℤ} {i : ℕ} (hi : i<56)
    (hn : res c t.q ≠ 0 → (slice i (column 13 c t)).mask ≠ 0) :
    (applyGate c (prepare t)).testBit i=true := by
  have hf : all56.testBit i = true := by rw [all56,Nat.testBit_two_pow_sub_one];exact decide_eq_true hi
  by_cases ht : t.q = 0
  · simp [applyGate,prepare,ht,hf]
  have hr : res c t.q < t.q := FC.Trace.res_lt _ (Nat.pos_of_ne_zero ht)
  simp only [applyGate,prepare,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range hr, Option.map_some,Option.getD_some]
  unfold mask
  split
  · exact hf
  · next h =>
      apply pack_mem (x:=⟨0,0,i⟩)
      exact List.mem_map.mpr ⟨i,List.mem_filter.mpr
        ⟨List.mem_range.mpr hi,decide_eq_true (hn h)⟩,rfl⟩

theorem screen_keep {c : ℤ} {k i : ℕ} {gs : List Gate}
    (hk : k.testBit i=true) (h : ∀ g∈gs, (applyGate c g).testBit i=true) :
    (screen c k gs).testBit i=true := by
  induction gs generalizing k with
  | nil => exact hk
  | cons g gs ih =>
    have ha : (k &&& applyGate c g).testBit i=true := by
      simp only [Nat.testBit_and,h g (by simp),hk,Bool.true_and]
    have hz : k &&& applyGate c g ≠ 0 := by
      intro hh
      simp [hh] at ha
    rw [screen,ite_eq_right hz]
    exact ih ha (fun g' hg => h g' (List.mem_cons_of_mem _ hg))

theorem survives {c : ℤ} {i Y T : ℕ} {ts : List Table} (hi : i<56)
    (h : Valid Y T ((columns 13 c ts).map (slice i))) :
    (screen c all56 (filters ts)).testBit i=true := by
  apply screen_keep (by rw [all56,Nat.testBit_two_pow_sub_one];exact decide_eq_true hi)
  intro g hg
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hg).1
  apply mask_keep hi
  intro hn
  have hs : slice i (column 13 c t) ∈ (columns 13 c ts).map (slice i) := by
    exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.mpr ⟨ht,decide_eq_true hn⟩))
  have hu := (h _ hs).2
  intro hz
  simp [accepts,hz] at hu

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.survives
