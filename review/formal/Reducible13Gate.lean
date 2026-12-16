import Reducible13Characters
import Dual24Trace

/-! Replace the reference curve columns by character columns. The
packet table, packed masks, row filters, and CRT verifier are those
of the original trace test. No information is used at q dividing c. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace FC.Thirteen.Red
open CRT Trace

def redRaw (q : ℕ) : Raw :=
  ⟨q,packets q,((List.range 576).map fun i => Red.tr i q).toArray⟩

def redTables (Q : ℕ) :=
  ((List.range (Q+1)).filter fun q => decide (5≤q ∧ q.Prime ∧ q≠13)).map
    fun q => tabulate 13 (redRaw q)

theorem keeps {p q a b i r : ℕ} (hp : 0<p) (hi : i<576) (ha : a<q) (hb : b<q)
    (he : (a^2+b^3)%q=r) (ht : res (freyTrace q a b) p = res (Red.tr i q) p) :
    (mget (tabulate p (redRaw q)) p r i).testBit b=true := by
  have hr : r < q := he ▸ Nat.mod_lt (a^2+b^3) (by omega)
  let x : Packet := ⟨r,freyTrace q a b,b⟩
  have hm : x ∈ packets q := by unfold x;rw [←he];exact packet_mem ha hb
  have hkey : key p x=r*p+res (Red.tr i q) p := by simp [key,x,ht]
  have hk : key p x < q*p := by
    rw [hkey]
    have := Nat.mul_le_mul_right p hr
    rw [Nat.succ_mul] at this
    have := res_lt (Red.tr i q) hp
    omega
  have hmem := bins_keep (n:=q*p) (key:=key p) hm hk
  have hit := pack_mem hmem
  simp only [mget,tabulate,redRaw,List.getElem?_toArray,Array.getElem?_map,
    List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some,←hkey]
  cases hx : (bins (q*p) (key p) (packets q))[key p x]? with
  | none => simp [hx] at hmem
  | some u => simpa only [hx,Option.map_some,Option.getD_some] using hit

theorem projects {a i Q T Y : ℕ} {b c : ℤ} (hQ : Q≤401) (hi : i<576) (ht : (T:ℤ)-Y=b)
    (he : (a:ℤ)^2+b^3=c^13) (h : Match a b c i) :
    Valid Y T ((columns 13 c (redTables Q)).map (slice i)) := by
  intro s hs
  obtain ⟨col,hcol,rfl⟩ := List.mem_map.mp hs
  obtain ⟨tab,htab,rfl⟩ := List.mem_map.mp hcol
  obtain ⟨hm,hr⟩ := List.mem_filter.mp htab
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  have hq' : 5 ≤ q ∧ q.Prime ∧ q≠13 := of_decide_eq_true (List.mem_filter.mp hq).2
  have h0 : 0<q := by omega
  have hh : q<Q+1 := List.mem_range.mp (List.mem_filter.mp hq).1
  have ht' := h q hq'.2.1 hq'.1 hq'.2.2 (by omega) (of_decide_eq_true hr)
  refine ⟨h0,?_⟩
  unfold accepts
  rw [ht]
  exact keeps (by decide) hi (Nat.mod_lt a h0) (res_lt b h0) (mod_eq h0 he) ht'

def universeMask : ℕ := 2^576-1

def mask (t : Table) (x : ℕ) : ℕ :=
  if x=0 then universeMask else
    let z := x^13 % t.q
    packB (((List.range 576).filter fun i => decide (mget t 13 z i ≠ 0)).map
      fun i => (⟨0,0,i⟩ : Packet))

def prepare (t : Table) : Dual.Gate :=
  ⟨t.q, ((List.range t.q).map (mask t)).toArray⟩

def used (g : Dual.Gate) : Bool := g.byResidue.any fun x => decide (x≠universeMask)
def filters (ts : List Table) := (ts.map prepare).filter used

theorem mask_keep {t : Table} {c : ℤ} {i : ℕ} (hi : i<576) (ht : t.q≠0)
    (hn : res c t.q ≠ 0 → (slice i (column 13 c t)).mask ≠ 0) :
    (Dual.applyGate c (prepare t)).testBit i=true := by
  have hf : universeMask.testBit i = true := by rw [universeMask,Nat.testBit_two_pow_sub_one];exact decide_eq_true hi
  have hr : res c t.q < t.q := FC.Trace.res_lt _ (Nat.pos_of_ne_zero ht)
  simp only [Dual.applyGate,prepare,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range hr, Option.map_some,Option.getD_some]
  unfold mask
  split
  · exact hf
  · next h =>
      apply pack_mem (x:=⟨0,0,i⟩)
      exact List.mem_map.mpr ⟨i,List.mem_filter.mpr
        ⟨List.mem_range.mpr hi,decide_eq_true (hn h)⟩,rfl⟩

theorem survives {c : ℤ} {i Y T : ℕ} {ts : List Table} (hi : i<576)
    (h : Valid Y T ((columns 13 c ts).map (slice i))) :
    (Dual.screen c universeMask (filters ts)).testBit i=true := by
  apply Dual.screen_keep (by rw [universeMask,Nat.testBit_two_pow_sub_one];exact decide_eq_true hi)
  intro g hg
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hg).1
  have ha := (List.mem_filter.mp hg).2
  have hnq : t.q≠0 := by
    intro hh
    simp [used,prepare,hh] at ha
  apply mask_keep hi hnq
  intro hn
  have hs : slice i (column 13 c t) ∈ (columns 13 c ts).map (slice i) := by
    exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.mpr ⟨ht,decide_eq_true hn⟩))
  have hu := (h _ hs).2
  intro hz
  simp [accepts,hz] at hu

end FC.Thirteen.Red
#print axioms FC.Thirteen.Red.projects
#print axioms FC.Thirteen.Red.survives
