import CRT

/-!
Local traces for Freitas–Naskręcki–Stoll. No modularity theorem is
asserted here. "FNS" gives the precise finite-field consequence needed.
The two traces use the same quadratic character, computed by enumeration.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace FC.Trace
open CRT

def character (q r : ℕ) : ℤ :=
  if r=0 then 0 else if (List.range q).any (fun x => decide (x*x%q=r)) then 1 else -1

def characters (q : ℕ) := ((List.range q).map (character q)).toArray

def ch (C : Array ℤ) (i : ℕ) := (C[i]?).getD 0

theorem ch_correct {i q : ℕ} (hi : i<q) : ch (characters q) i=character q i := by
  simp only [ch,characters,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range hi,Option.map_some,Option.getD_some]

def curve (j : ℕ) (x : ℤ) : ℤ :=
  -- Discriminant in y for the first two curves. A factor 4 is removed
  -- from the other five discriminants (a square for q >= 5).
  match j with
  | 0 => 1+4*(x^3-7)                  -- 27a1
  | 1 => x^2+4*(x^3-x^2+12*x+8)       -- 54a1
  | 2 => x^3+x^2-2*x                  -- 96a1
  | 3 => x^3+3*x                      -- 288a1
  | 4 => x^3-3*x+6                    -- 864a1
  | 5 => x^3-24*x+48                  -- 864b1
  | _ => x^3+24*x-16                  -- 864c1

def twist (i : ℕ) : ℤ := ([1,-1,2,-2,3,-3,6,-6][i%8]?).getD 0

def refTrace (q i : ℕ) : ℤ :=
  let X := characters q
  let tr := -((List.range q).map (fun x => ch X (res (curve (i/8) x) q))).sum
  tr * ch X (res (twist i) q)

def terms (q b : ℕ) := (List.range q).map (fun x => x*x*x+3*b*x)

def tr (q : ℕ) (X : Array ℤ) (P : List ℕ) (a : ℕ) : ℤ :=
  let s := 2*(q-a)
  (-((P.map fun t => ch X ((t+s)%q)).sum))

def freyTrace (q a b : ℕ) : ℤ := tr q (characters q) (terms q b) a

def Matches (p a : ℕ) (b c : ℤ) (i : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q → q ≠ p → res c q ≠ 0 →
  res (freyTrace q (a%q) (res b q)) p = res (refTrace q i) p

def FNS : Prop := ∀ (p a : ℕ) (b c : ℤ), 17 ≤ p → p.Prime → 0 < a →
  b≠0 → 2 ≤ c.natAbs → b.natAbs.Coprime c.natAbs →
  (a:ℤ)^2+b^3=c^p → ∃ i : ℕ, i<56 ∧ Matches p a b c i

theorem res_lt (x : ℤ) {q : ℕ} (h : 0<q) : res x q < q := by
  exact (Int.toNat_lt_of_ne_zero h.ne').mpr (Int.emod_lt_of_pos x (by omega))

theorem res_pow (x : ℤ) (n q : ℕ) (hq : 0<q) :
    (x^n)%(q:ℤ) = ((res x q:ℤ)^n)%q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Int.mul_emod,ih,Int.mul_emod ((res x q:ℤ)^n)]
    have h : (res x q:ℤ)%q = x%q := by
      unfold res
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_emod]
    rw [h]

theorem mod_eq {a p q : ℕ} {b c : ℤ} (hq : 0<q) (he : (a:ℤ)^2+b^3=c^p) :
    ((a%q)^2+(res b q)^3)%q=(res c q)^p%q := by
  have hh := congrArg (fun z : ℤ => z%q) he
  change ((a:ℤ)^2+b^3)%(q:ℤ) = c^p%(q:ℤ) at hh
  rw [Int.add_emod,res_pow _ _ _ hq,res_pow b _ _ hq,res_pow c _ _ hq,←Int.add_emod] at hh
  have ha : res (a:ℤ) q = a%q := by unfold res;rw [←Int.natCast_emod,Int.toNat_natCast]
  rw [ha] at hh
  exact_mod_cast hh

structure Packet where
  rhs : ℕ
  trace : ℤ
  b : ℕ

def packets (q : ℕ) : List Packet :=
  let X := characters q
  let V := List.range q
  V.flatMap fun b =>
    let P := terms q b
    let cube := b*b*b
    V.map fun a => ⟨(a*a+cube)%q, tr q X P a,b⟩

theorem packet_mem {q a b : ℕ} (ha : a<q) (hb : b<q) :
    (⟨(a^2+b^3)%q, freyTrace q a b,b⟩ : Packet) ∈ packets q := by
  unfold packets
  apply List.mem_flatMap.mpr
  refine ⟨b,List.mem_range.mpr hb,List.mem_map.mpr ⟨a,List.mem_range.mpr ha,?_⟩⟩
  simp only [freyTrace,pow_succ,pow_zero,one_mul]

def packB (xs : List Packet) := xs.foldl (fun m x => m ||| (1 <<< x.b)) (0:ℕ)

theorem pack_mem {x : Packet} {xs : List Packet} (h : x ∈ xs) :
    (packB xs).testBit x.b = true := by
  have aux (ys : List Packet) (k : ℕ) (hh : x ∈ ys ∨ k.testBit x.b=true) :
      (ys.foldl (fun m y => m ||| (1 <<< y.b)) k).testBit x.b=true := by
    induction ys generalizing k with
    | nil => simpa using hh
    | cons a L ih =>
      rw [List.foldl_cons]
      apply ih
      rcases hh with h1|h2
      · rcases List.mem_cons.mp h1 with rfl|h'
        · right
          simp [Nat.testBit_or,Nat.shiftLeft_eq]
        · exact Or.inl h'
      · right
        simp [Nat.testBit_or,h2]
  exact aux xs 0 (Or.inl h)

/-- A prime's data can be shared by all the exponents. -/
structure Raw where
  q : ℕ
  data : List Packet
  refs : Array ℤ

def raw (q : ℕ) : Raw := ⟨q,packets q,((List.range 56).map (refTrace q)).toArray⟩

def key (p : ℕ) (r : Packet) := r.rhs*p + res r.trace p

structure Table where
  q : ℕ
  masks : Array ℕ
  refs : Array ℕ

def tabulate (p : ℕ) (x : Raw) : Table :=
  let B := bins (x.q*p) (key p) x.data
  ⟨x.q,B.map packB,x.refs.map (fun t => res t p)⟩

def mget (M : Table) (p r i : ℕ) :=
  (M.masks[r*p+(M.refs[i]?).getD 0]?).getD 0


theorem mget_keeps {p q a b i r : ℕ} (hp : 0<p) (hi : i<56) (ha : a<q) (hb : b<q)
    (he : (a^2+b^3)%q=r) (ht : res (freyTrace q a b) p = res (refTrace q i) p) :
    (mget (tabulate p (raw q)) p r i).testBit b=true := by
  have hr : r < q := he ▸ Nat.mod_lt (a^2+b^3) (by omega)
  let x : Packet := ⟨r,freyTrace q a b,b⟩
  have hm : x ∈ packets q := by unfold x;rw [←he];exact packet_mem ha hb
  have hkey : key p x=r*p+res (refTrace q i) p := by simp [key,x,ht]
  have hk : key p x < q*p := by
    rw [hkey]
    have := Nat.mul_le_mul_right p hr
    rw [Nat.succ_mul] at this
    have := res_lt (refTrace q i) hp
    omega
  have hmem := bins_keep (n:=q*p) (key:=key p) hm hk
  have hit := pack_mem hmem
  simp only [mget,tabulate,raw,List.getElem?_toArray,Array.getElem?_map,
    List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some,←hkey]
  cases hx : (bins (q*p) (key p) (packets q))[key p x]? with
  | none => simp [hx] at hmem
  | some u => simpa only [hx,Option.map_some,Option.getD_some] using hit

end FC.Trace
#print axioms FC.Trace.mget_keeps
#print axioms FC.Trace.mod_eq
