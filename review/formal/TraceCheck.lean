import Traces

/-! All choices of auxiliary moduli and CRT splits are computed from scratch.
The heuristic only affects speed. The split is verified by CRT.verify. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace FC.Trace
open CRT

abbrev Size := ℕ × ℕ  -- (modulus, number of allowed residues)

def choose (Y M n : ℕ) : List Size → List Size
  | [] => []
  | (q,b)::L =>
    let M' := M*q
    let n' := n*b
    let done := (2*Y < M' ∧ Y^2*n' < 9*M'^2)
    (q,b) :: (if done then [] else choose Y M' n' L)

def balance (l r : ℕ) (L R : List ℕ) : List Size → Plan
  | [] => if r ≤ l then ⟨L,R⟩ else ⟨R,L⟩
  | (q,b)::S => if l ≤ r then balance (l*b) r (q::L) R S
                else balance l (r*b) L (q::R) S

def plan (Y : ℕ) (S : List Slice) : Plan :=
  let sizes := S.map fun s => (s.q, ((List.range s.q).filter s.mask.testBit).length)
  let trial := sizes.mergeSort (fun i j => decide (i.2^4*j.1 ≤ j.2^4*i.1))
  let main := choose Y 1 1 trial
  balance 1 1 [] [] (main.mergeSort fun i j => decide (j.2 ≤ i.2))

structure Column where
  p : ℕ
  target : ℕ
  t : Table

def column (p : ℕ) (c : ℤ) (t : Table) : Column := ⟨p,(res c t.q)^p%t.q,t⟩

def slice (i : ℕ) (x : Column) : Slice := ⟨x.t.q, mget x.t x.p x.target i⟩

def checkIdx (Y c : ℕ) (U : List Column) (i : ℕ) : Bool :=
  if U.any (fun x => decide ((slice i x).mask=0)) then true else
    let S := U.map (slice i)
    verify Y c S (plan Y S)

def columns (p : ℕ) (c : ℤ) (L : List Table) : List Column :=
  (L.filter fun t => decide (res c t.q ≠ 0)).map (column p c)

def forC (p : ℕ) (L : List Table) (c : ℤ) : Bool :=
  let U := columns p c L
  (List.range 56).all (checkIdx (bCap p) c.natAbs U)

def checkC (p : ℕ) (L : List Table) (c : ℕ) : Bool :=
  if c<2 ∨ 2^bits23 p ≤ c^p then true else forC p L c && forC p L (-↑c)

def tables (p : ℕ) (R : List Raw) :=
  (R.filter fun r => decide (r.q≠p)).map (tabulate p)

def checkP (R : List Raw) (p : ℕ) : Bool :=
  let T := tables p R
  (List.range (cCap p+1)).all (checkC p T)

def data (Q : ℕ) := ((List.range (Q+1)).filter fun q =>
  decide (5 ≤ q ∧ q.Prime)).map raw

def primes (lo hi : ℕ) :=
  (List.range hi).filter fun p => decide (lo ≤ p ∧ p.Prime)

def batch (lo hi Q : ℕ) : Bool :=
  let R := data Q
  (primes lo hi).all (checkP R)

theorem valid_projection {p a i Q T : ℕ} {b c : ℤ}
    (hp : 0<p) (hi : i<56) (ht : (T:ℤ)-bCap p=b)
    (he : (a:ℤ)^2+b^3=c^p) (h : Matches p a b c i) :
    Valid (bCap p) T ((columns p c (tables p (data Q))).map (slice i)) := by
  intro s hs
  obtain ⟨col,hcol,rfl⟩ := List.mem_map.mp hs
  obtain ⟨tab,htab,rfl⟩ := List.mem_map.mp hcol
  obtain ⟨hm,hr⟩ := List.mem_filter.mp htab
  obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hm
  obtain ⟨hraw,hn⟩ := List.mem_filter.mp hr'
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hraw
  have hq' : 5 ≤ q ∧ q.Prime := of_decide_eq_true (List.mem_filter.mp hq).2
  have h0 : 0<q := by omega
  have ht' := h q hq'.2 hq'.1 (of_decide_eq_true hn) (of_decide_eq_true hr)
  refine ⟨h0,?_⟩
  unfold accepts
  rw [ht]
  exact mget_keeps hp hi (Nat.mod_lt a h0) (res_lt b h0) (mod_eq h0 he) ht'

theorem idx_sound {i Y c T : ℕ} {U : List Column}
    (h : Valid Y T (U.map (slice i))) (ht : T ≤ 2*Y) (h0 : T ≠ Y)
    (hg : ((T:ℤ)-Y).natAbs.gcd c = 1) (hc : checkIdx Y c U i=true) : False := by
  have hn : ¬U.any (fun x => decide ((slice i x).mask=0))=true := by
    intro he
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp he
    have h1 := (h (slice i x) (List.mem_map.mpr ⟨x,hx,rfl⟩)).2
    have hz : (slice i x).mask=0 := of_decide_eq_true he
    simp [accepts,hz] at h1
  rw [checkIdx,ite_eq_right hn] at hc
  exact verify_sound h ht h0 hg hc

theorem signed_sound (f : FNS) {p a Q : ℕ} {b c : ℤ}
    (hp : 17 ≤ p) (pr : p.Prime) (ha : 0<a)
    (hb : b≠0) (hc : 2 ≤ c.natAbs) (hg : b.natAbs.Coprime c.natAbs)
    (he : (a:ℤ)^2+b^3=c^p) (hy : b.natAbs ≤ bCap p)
    (check : forC p (tables p (data Q)) c = true) : False := by
  obtain ⟨i,hi,hm⟩ := f p a b c hp pr ha hb hc hg he
  let T := (b+(bCap p:ℤ)).toNat
  have ht : (T:ℤ)-bCap p=b := by unfold T;omega
  have hv := valid_projection (Q:=Q) (by omega : 0<p) hi ht he hm
  exact idx_sound hv (by omega) (by omega) (by rw [ht];exact hg.gcd_eq_one)
    (List.all_eq_true.mp check i (List.mem_range.mpr hi))

theorem batch_sound (f : FNS) {lo hi Q : ℕ} (checked : batch lo hi Q=true)
    {p a b c : ℕ} (hp : 17 ≤ p) (hl : lo ≤ p) (hu : p < hi) (pr : p.Prime)
    (hc : 2 ≤ c) (hcap : c ≤ cCap p) (hb : b ≤ bCap p) (hbits : c^p < 2^bits23 p)
    (prim : Primitive (a^2) (b^3) (c^p)) : False := by
  have hm : p ∈ primes lo hi :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hu,decide_eq_true ⟨hl,pr⟩⟩
  have hr := List.all_eq_true.mp checked p hm
  have hh : checkC p (tables p (data Q)) c=true :=
    List.all_eq_true.mp hr c (List.mem_range.mpr (by omega))
  have hn : ¬(c<2 ∨ 2^bits23 p ≤ c^p) := by omega
  simp only [checkC,hn,ite_false,Bool.and_eq_true] at hh
  obtain ⟨ha,hb',_,_,_,hcop,he⟩ := prim
  have apos : 0 < a := by by_contra! h; simp [show a=0 by omega] at ha
  have bn : (b:ℤ) ≠ 0 := by intro e; simp [show b=0 by omega] at hb'
  have g : b.Coprime c := by
    have ht : (b^3).Coprime (c^p) := hcop
    rwa [Nat.coprime_pow_left_iff (by decide),Nat.coprime_pow_right_iff (by omega)] at ht
  have hodd := pr.odd_of_ne_two (by omega)
  rcases he with e|e|e
  · exact signed_sound f hp pr apos bn (by simpa using hc) (by simpa using g)
      (by exact_mod_cast e) (by simpa using hb) hh.1
  · have e' : (a:ℤ)^2+c^p=(b:ℤ)^3 := by exact_mod_cast e
    exact signed_sound f hp pr apos (neg_ne_zero.mpr bn) (by simpa using hc) (by simpa using g)
      (by rw [hodd.neg_pow];linarith) (by simpa using hb) hh.2
  · have e' : (b:ℤ)^3+c^p=(a:ℤ)^2 := by exact_mod_cast e
    exact signed_sound f hp pr apos (neg_ne_zero.mpr bn) (by simpa using hc) (by simpa using g)
      (by linarith) (by simpa using hb) hh.1

end FC.Trace
#print axioms FC.Trace.signed_sound
#print axioms FC.Trace.batch_sound
