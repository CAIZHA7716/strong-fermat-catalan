import Reducible13Trace
import LiteratureFNS

/-! Only the small signed solution being tested needs a trace formula.
The curve or the character must work at all relevant primes at once.
The two alternatives use actual point counts on the Frey model. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace FC.Thirteen.Dual
open CRT Trace
variable {a : ℕ} {b c : ℤ}

def Frobenius401 (a : ℕ) (b c : ℤ) :=
  ∃ E∈Papers.reference, ∃ d∈Papers.twistSet, ∀ (q : ℕ) [Fact q.Prime],
    5≤q → q≠13 → q≤401 → (¬(q:ℤ)∣c) →
      (frey a b).trace q ≡ E.trace q * legendreSym q d [ZMOD (13:ℤ)]

def Counts13 (a : ℕ) (b c : ℤ) : Prop :=
  Frobenius401 a b c ∨ Red.RedMatches a b c

def BoxCounts13 : Prop :=
  ∀ (a : ℕ) (b c : ℤ), Papers.signed 13 a b c → 2≤c.natAbs →
    b.natAbs<2^96 → c.natAbs<2^20 → Counts13 a b c

theorem of_frobenius (h : Papers.Frobenius 13 a b c) : Counts13 a b c := by
  obtain ⟨E,hE,d,hd,hh⟩ := h
  left
  exact ⟨E,hE,d,hd,fun q _ hq hn _ => hh q hq hn⟩

def Matches401 (a : ℕ) (b c : ℤ) (i : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → 5≤q → q≠13 → q≤401 → res c q≠0 →
    res (freyTrace q (a%q) (res b q)) 13=res (refTrace q i) 13

theorem Frobenius401.index (h : Frobenius401 a b c) :
    ∃ i<56, Matches401 a b c i := by
  obtain ⟨E,he,d,hd,hf⟩ := h
  obtain ⟨j,hj,hE⟩ := Papers.model_index he
  obtain ⟨i,hi,hi',hd'⟩ := Papers.twist_index hd hj
  refine ⟨i,hi,?_⟩
  intro q hq h5 hqp hQ hnc
  let _ : Fact q.Prime := ⟨hq⟩
  have hn : ¬(q:ℤ)∣c := fun h => hnc (by simp [res,Int.emod_eq_zero_of_dvd h])
  rw [frey_exact h5,ref_exact h5,hi',hE,hd']
  exact congrArg Int.toNat (hf q h5 hqp hQ hn)

theorem project401 {a i Q T Y : ℕ} {b c : ℤ} (hQ : Q≤401) (hi : i<56) (ht : (T:ℤ)-Y=b)
    (he : (a:ℤ)^2+b^3=c^13) (h : Matches401 a b c i) :
    Valid Y T ((columns 13 c (tables 13 (data Q))).map (slice i)) := by
  intro s hs
  obtain ⟨col,hcol,rfl⟩ := List.mem_map.mp hs
  obtain ⟨tab,htab,rfl⟩ := List.mem_map.mp hcol
  obtain ⟨hm,hr⟩ := List.mem_filter.mp htab
  obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hm
  obtain ⟨hraw,hn⟩ := List.mem_filter.mp hr'
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hraw
  have hq' : 5 ≤ q ∧ q.Prime := of_decide_eq_true (List.mem_filter.mp hq).2
  have h0 : 0<q := by omega
  have hh : q<Q+1 := List.mem_range.mp (List.mem_filter.mp hq).1
  have ht' := h q hq'.2 hq'.1 (of_decide_eq_true hn) (by omega) (of_decide_eq_true hr)
  refine ⟨h0,?_⟩
  unfold accepts
  rw [ht]
  exact mget_keeps (by decide) hi (Nat.mod_lt a h0) (res_lt b h0) (mod_eq h0 he) ht'

theorem examine401 {a i Q T Y : ℕ} {b c : ℤ}
    (hQ : Q≤401) (hi : i<56) (ht : (T:ℤ)-Y=b)
    (he : (a:ℤ)^2+b^3=c^13) (h : Matches401 a b c i)
    (ht' : T≤2*Y) (hb : b≠0) (hg : b.natAbs.Coprime c.natAbs)
    (test : examine (tables 13 (data Q)) (filters (tables 13 (data Q))) Y c=true) :
    False := by
  let ts := tables 13 (data Q)
  let z := screen c all56 (filters ts)
  have hv := project401 (Y:=Y) hQ hi ht he h
  have hz : z.testBit i = true := survives hi hv
  have hz0 : z≠0 := by intro hh;simp [hh] at hz
  have hm : (columns 13 c ts).map (slice i) ∈ systems ts z c :=
    List.mem_eraseDups.mpr (List.mem_map.mpr
      ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,hz⟩,rfl⟩)
  change (if z=0 then true else (systems ts z c).all fun S => verify Y c.natAbs S (plan Y S))=true at test
  rw [ite_eq_right hz0] at test
  exact verify_sound hv ht' (by omega) (by rw [ht];exact hg.gcd_eq_one)
    (List.all_eq_true.mp test _ hm)

theorem run401 {C Q Y a : ℕ} {b c : ℤ} (hQ : Q≤401) (f : Frobenius401 a b c)
    (hb : b≠0) (hc : 2 ≤ c.natAbs) (hg : b.natAbs.Coprime c.natAbs)
    (he : (a:ℤ)^2+b^3=c^13)
    (hy : b.natAbs ≤ Y) (hu : c.natAbs<C)
    (check : run Y C (tables 13 (data Q))=true) : False := by
  obtain ⟨i,hi,hm⟩ := f.index
  have h := List.all_eq_true.mp check c.natAbs (List.mem_range.mpr hu)
  simp only [ite_eq_right (not_lt.mpr hc),Bool.and_eq_true] at h
  apply examine401 (a:=a) (T:=(b+(Y:ℤ)).toNat) (Y:=Y) (Q:=Q)
    hQ hi (by omega) he hm (by omega) hb hg
  rcases le_total 0 c with hp|hn
  · simpa only [Int.natCast_natAbs,abs_of_nonneg hp] using h.1
  · simpa only [Int.natCast_natAbs,abs_of_nonpos hn,neg_neg] using h.2

theorem terminal_if (hs : Papers.signed 13 a b c) (hc : 2≤c.natAbs)
    (hy : b.natAbs<2^96) (hu : c.natAbs<2^20) (h : Counts13 a b c)
    (refOK : run boundY boundC (tables 13 (data 401))=true) (redOK : Red.test=true) :
    False := by
  obtain ⟨_,hb,_,hg,he⟩ := hs
  rcases h with hf|hr
  · exact run401 (Q:=401) (Y:=boundY) (C:=boundC) (by decide) hf hb hc hg he
      (by unfold boundY; omega) hu refOK
  exact Red.signed hr hb hc hg he hy hu redOK

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.terminal_if
