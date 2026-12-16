import Dual24Gate

/-! Sign-complete terminal sieve. A gate is checked in O(1) per prime.
Only a base with a nonempty set of twists requires the full CRT test.
Identical systems of congruences are checked once. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FC.Thirteen.Dual
open CRT Trace

deriving instance DecidableEq for FC.CRT.Slice

def systems (ts : List Table) (z : ℕ) (c : ℤ) :=
  let U := columns 13 c ts
  (((List.range 56).filter z.testBit).map fun i => U.map (slice i)).eraseDups

def examine (ts : List Table) (gs : List Gate) (Y : ℕ) (c : ℤ) : Bool :=
  let z := screen c all56 gs
  if z = 0 then true else
    (systems ts z c).all fun S => verify Y c.natAbs S (plan Y S)

def run (Y C : ℕ) (ts : List Table) : Bool :=
  let gs := filters ts
  (List.range C).all fun k =>
    if k < 2 then true else examine ts gs Y k && examine ts gs Y (-↑k)

theorem examine_sound {a i Q T Y : ℕ} {b c : ℤ}
    (hi : i<56) (ht : (T:ℤ)-Y=b)
    (he : (a:ℤ)^2+b^3=c^13) (h : Matches 13 a b c i)
    (ht' : T≤2*Y) (hb : b≠0) (hg : b.natAbs.Coprime c.natAbs)
    (test : examine (tables 13 (data Q)) (filters (tables 13 (data Q))) Y c=true) :
    False := by
  let ts := tables 13 (data Q)
  let z := screen c all56 (filters ts)
  have hv := project (Y:=Y) (Q:=Q) hi ht he h
  have hz : z.testBit i = true := survives hi hv
  have hz0 : z≠0 := by intro hh;simp [hh] at hz
  have hm : (columns 13 c ts).map (slice i) ∈ systems ts z c :=
    List.mem_eraseDups.mpr (List.mem_map.mpr
      ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,hz⟩,rfl⟩)
  change (if z=0 then true else (systems ts z c).all fun S => verify Y c.natAbs S (plan Y S))=true at test
  rw [ite_eq_right hz0] at test
  exact verify_sound hv ht' (by omega) (by rw [ht];exact hg.gcd_eq_one)
    (List.all_eq_true.mp test _ hm)

theorem run_sound {C Q Y a : ℕ} {b c : ℤ} (f : Mod13) (ha : 0<a)
    (hb : b≠0) (hc : 2 ≤ c.natAbs) (hg : b.natAbs.Coprime c.natAbs)
    (he : (a:ℤ)^2+b^3=c^13)
    (hy : b.natAbs ≤ Y) (hu : c.natAbs<C)
    (check : run Y C (tables 13 (data Q))=true) : False := by
  obtain ⟨i,hi,hm⟩ := f a b c ha hb hc hg he
  have h := List.all_eq_true.mp check c.natAbs (List.mem_range.mpr hu)
  simp only [ite_eq_right (not_lt.mpr hc),Bool.and_eq_true] at h
  apply examine_sound (a:=a) (T:=(b+(Y:ℤ)).toNat) (Y:=Y) (Q:=Q)
    hi (by omega) he hm (by omega) hb hg
  rcases le_total 0 c with hp|hn
  · simpa only [Int.natCast_natAbs,abs_of_nonneg hp] using h.1
  · simpa only [Int.natCast_natAbs,abs_of_nonpos hn,neg_neg] using h.2

def boundY : ℕ := 2^96-1
def boundC : ℕ := 2^20

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.run_sound
