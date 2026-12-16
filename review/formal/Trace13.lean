import TraceCheck

/-! Same seven curves and eight twists, specialized to p=13, with
a different size parameter. Two exhaustive tests. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace FC.Thirteen
open CRT Trace

def Mod13 : Prop := ∀ (a : ℕ) (b c : ℤ), 0<a →
  b≠0 → 2 ≤ c.natAbs → b.natAbs.Coprime c.natAbs →
  (a:ℤ)^2+b^3=c^13 → ∃ i : ℕ, i<56 ∧ Matches 13 a b c i

def NoSimple (c : ℕ) := ∀ q : ℕ, q≠2 → q≠3 → c.factorization q ≠ 1

def simpleTest (c : ℕ) := c.primeFactorsList.all fun q =>
  decide (q=2 ∨ q=3 ∨ c.primeFactorsList.count q≠1)

theorem test_ok {c : ℕ} (h : NoSimple c) : simpleTest c = true := by
  apply List.all_eq_true.mpr
  intro q _
  apply decide_eq_true
  rw [Nat.primeFactorsList_count_eq]
  by_cases hq : q=2
  · exact Or.inl hq
  by_cases h3 : q=3
  · exact Or.inr (Or.inl h3)
  exact Or.inr (Or.inr (h q hq h3))

def test (Y : ℕ) (L : List Table) (c : ℤ) : Bool :=
  let U := columns 13 c L
  (List.range 56).all (checkIdx Y c.natAbs U)

def both (Y : ℕ) (L : List Table) (c : ℕ) := test Y L c && test Y L (-↑c)

def Ys := 436341478645
def Yr := 14992579045373282113035

def small : Bool :=
  let L := tables 13 (data 113)
  (List.range 486).all fun c => if c<2 then true else both Ys L c

def restricted : Bool :=
  let L := tables 13 (data 167)
  (List.range 131072).all fun c => if c<2 then true else
    if simpleTest c then both Yr L c else true

theorem project {a i Q T Y : ℕ} {b c : ℤ} (hi : i<56) (ht : (T:ℤ)-Y=b)
    (he : (a:ℤ)^2+b^3=c^13) (h : Matches 13 a b c i) :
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
  have ht' := h q hq'.2 hq'.1 (of_decide_eq_true hn) (of_decide_eq_true hr)
  refine ⟨h0,?_⟩
  unfold accepts
  rw [ht]
  exact mget_keeps (by decide) hi (Nat.mod_lt a h0) (res_lt b h0) (mod_eq h0 he) ht'

theorem signed (f : Mod13) {a Q Y : ℕ} {b c : ℤ}
    (ha : 0<a) (hb : b≠0) (hc : 2≤c.natAbs) (hg : b.natAbs.Coprime c.natAbs)
    (he : (a:ℤ)^2+b^3=c^13) (hy : b.natAbs ≤ Y)
    (check : test Y (tables 13 (data Q)) c=true) : False := by
  obtain ⟨i,hi,hm⟩ := f a b c ha hb hc hg he
  let T := (b+(Y:ℤ)).toNat
  have ht : (T:ℤ)-Y=b := by unfold T;omega
  have hv := project (Q:=Q) hi ht he hm
  exact idx_sound hv (by omega) (by omega) (by rw [ht];exact hg.gcd_eq_one)
    (List.all_eq_true.mp check i (List.mem_range.mpr hi))

theorem all_signs (f : Mod13) {a b c Q Y : ℕ} (hc : 2≤c) (hb : b≤Y)
    (hp : Primitive (a^2) (b^3) (c^13)) (h : both Y (tables 13 (data Q)) c=true) : False := by
  obtain ⟨ha,hb',_,_,_,hcop,he⟩ := hp
  have apos : 0 < a := by by_contra! h; simp [show a=0 by omega] at ha
  have bn : (b:ℤ) ≠ 0 := by intro e; simp [show b=0 by omega] at hb'
  have g : b.Coprime c := by
    have ht : (b^3).Coprime (c^13) := hcop
    rwa [Nat.coprime_pow_left_iff (by decide),Nat.coprime_pow_right_iff (by decide)] at ht
  rw [both,Bool.and_eq_true] at h
  rcases he with e|e|e
  · exact signed f apos bn (by simpa using hc) (by simpa using g) (by exact_mod_cast e)
      (by simpa using hb) h.1
  · have e' : (a:ℤ)^2+c^13=(b:ℤ)^3 := by exact_mod_cast e
    exact signed f apos (neg_ne_zero.mpr bn) (by simpa using hc) (by simpa using g)
      (by rw [(show Odd 13 from ⟨6,rfl⟩).neg_pow];linarith) (by simpa using hb) h.2
  · have e' : (b:ℤ)^3+c^13=(a:ℤ)^2 := by exact_mod_cast e
    exact signed f apos (neg_ne_zero.mpr bn) (by simpa using hc) (by simpa using g)
      (by linarith) (by simpa using hb) h.1

theorem finite_small (f : Mod13) (ok : small=true) {a b c : ℕ} (hc : 2≤c)
    (hp : Primitive (a^2) (b^3) (c^13)) (h : Box 116 (a^2) (b^3) (c^13)) : False := by
  unfold Box mx at h
  have hb : b≤Ys := by
    by_contra! he
    have hh : (Ys+1)^3 ≤ b^3 := Nat.pow_le_pow_left he 3
    have : 2^116 ≤ (Ys+1)^3 := by decide +kernel
    omega
  have h1 : c<486 := by
    by_contra! he
    have hh := Nat.pow_le_pow_left he 13
    have : (2:ℕ)^116 ≤ 486^13 := by decide +kernel
    omega
  have hs := List.all_eq_true.mp ok c (List.mem_range.mpr h1)
  simp only [ite_eq_right (not_lt_of_ge hc)] at hs
  exact all_signs f hc hb hp hs

theorem finite_restricted (f : Mod13) (ok : restricted=true) {a b c : ℕ} (hc : 2≤c)
    (hp : Primitive (a^2) (b^3) (c^13)) (ns : NoSimple c)
    (h : max (b^3) (c^13) < 2^221) : False := by
  have hb : b≤Yr := by
    by_contra! he
    have hh : (Yr+1)^3 ≤ b^3 := Nat.pow_le_pow_left he 3
    have : 2^221 ≤ (Yr+1)^3 := by decide +kernel
    omega
  have h1 : c<131072 := by
    by_contra! he
    have hh := Nat.pow_le_pow_left he 13
    have : (2:ℕ)^221 ≤ 131072^13 := by decide +kernel
    omega
  have hs := List.all_eq_true.mp ok c (List.mem_range.mpr h1)
  simp only [ite_eq_right (not_lt_of_ge hc),test_ok ns,ite_true] at hs
  exact all_signs f hc hb hp hs

end FC.Thirteen
#print axioms FC.Thirteen.finite_small
#print axioms FC.Thirteen.finite_restricted
