import Reducible13Gate

/-! Signed final interval test for the reducible branch. The list
of character codes has size 576. Equal systems are removed only
after every column for this signed c has been formed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FC.Thirteen.Red
open CRT Trace

def systems (ts : List Table) (z : ℕ) (c : ℤ) :=
  let U := columns 13 c ts
  (((List.range 576).filter z.testBit).map fun i => U.map (slice i)).eraseDups

def examine (ts : List Table) (gs : List Dual.Gate) (Y : ℕ) (c : ℤ) : Bool :=
  let z := Dual.screen c universeMask gs
  if z = 0 then true else
    (systems ts z c).all fun S => verify Y c.natAbs S (plan Y S)

def run (Y C : ℕ) (ts : List Table) : Bool :=
  let gs := filters ts
  (List.range C).all fun k =>
    if k < 2 then true else examine ts gs Y k && examine ts gs Y (-↑k)

theorem examine_sound {a i Q T Y : ℕ} {b c : ℤ}
    (hQ : Q≤401) (hi : i<576) (ht : (T:ℤ)-Y=b)
    (he : (a:ℤ)^2+b^3=c^13) (h : Match a b c i)
    (ht' : T≤2*Y) (hb : b≠0) (hg : b.natAbs.Coprime c.natAbs)
    (test : examine (redTables Q) (filters (redTables Q)) Y c=true) :
    False := by
  let ts := redTables Q
  let z := Dual.screen c universeMask (filters ts)
  have hv := projects (Y:=Y) hQ hi ht he h
  have hz : z.testBit i = true := survives hi hv
  have hz0 : z≠0 := by intro hh;simp [hh] at hz
  have hm : (columns 13 c ts).map (slice i) ∈ systems ts z c :=
    List.mem_eraseDups.mpr (List.mem_map.mpr
      ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,hz⟩,rfl⟩)
  change (if z=0 then true else (systems ts z c).all fun S => verify Y c.natAbs S (plan Y S))=true at test
  rw [ite_eq_right hz0] at test
  exact verify_sound hv ht' (by omega) (by rw [ht];exact hg.gcd_eq_one)
    (List.all_eq_true.mp test _ hm)

theorem run_sound {C Q Y a : ℕ} {b c : ℤ} (hQ : Q≤401) (hred : RedMatches a b c)
    (hb : b≠0) (hc : 2 ≤ c.natAbs) (hg : b.natAbs.Coprime c.natAbs)
    (he : (a:ℤ)^2+b^3=c^13)
    (hy : b.natAbs ≤ Y) (hu : c.natAbs<C)
    (check : run Y C (redTables Q)=true) : False := by
  obtain ⟨i,hi,hm⟩ := hred.code
  have h := List.all_eq_true.mp check c.natAbs (List.mem_range.mpr hu)
  simp only [ite_eq_right (not_lt.mpr hc),Bool.and_eq_true] at h
  apply examine_sound (a:=a) (T:=(b+(Y:ℤ)).toNat) (Y:=Y) hQ
    hi (by omega) he hm (by omega) hb hg
  rcases le_total 0 c with hp|hn
  · simpa only [Int.natCast_natAbs,abs_of_nonneg hp] using h.1
  · simpa only [Int.natCast_natAbs,abs_of_nonpos hn,neg_neg] using h.2

def test := run Dual.boundY Dual.boundC (redTables 401)

theorem signed {a : ℕ} {b c : ℤ} (hred : RedMatches a b c)
    (hb : b≠0) (hc : 2 ≤ c.natAbs) (hg : b.natAbs.Coprime c.natAbs)
    (he : (a:ℤ)^2+b^3=c^13) (hy : b.natAbs < 2^96)
    (hu : c.natAbs<2^20) (ok : test=true) : False :=
  run_sound (Q:=401) (Y:=Dual.boundY) (C:=Dual.boundC) (by decide) hred hb hc hg he
    (by unfold Dual.boundY;omega) hu ok

end FC.Thirteen.Red
#print axioms FC.Thirteen.Red.run_sound
#print axioms FC.Thirteen.Red.signed
