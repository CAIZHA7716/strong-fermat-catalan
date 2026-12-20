import Std

/-!
Exact Fermat–Catalan classification, elementary part.
All results below are kernel-checked implications. The assumptions in Inputs
are mathematical propositions supplied as arguments. This file does not
supply evidence for those separate mathematical inputs.
-/
set_option autoImplicit false
namespace FC

abbrev Triple := Nat × Nat × Nat

def canon (a b c : Nat) : Triple :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  (lo, a + b + c - lo - hi, hi)

theorem canon_sum {a b c : Nat} (h : a + b = c) :
    canon a b c = (min a b, max a b, c) := by
  unfold canon
  simp only [Prod.mk.injEq]
  omega

theorem canon12 (a b c : Nat) : canon a b c = canon b a c := by
  unfold canon
  simp only [Prod.mk.injEq]
  omega

theorem canon23 (a b c : Nat) : canon a b c = canon a c b := by
  unfold canon
  simp only [Prod.mk.injEq]
  omega

abbrev Hyper (i j k : Nat) : Prop := i*j + i*k + j*k < i*j*k

/-- Values, in any order, with one the sum of the other two. -/
abbrev Primitive (a b c : Nat) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧
  a.gcd b = 1 ∧ a.gcd c = 1 ∧ b.gcd c = 1 ∧
  (a+b=c ∨ a+c=b ∨ b+c=a)

theorem prim12 {a b c : Nat} (h : Primitive a b c) : Primitive b a c := by
  obtain ⟨ha,hb,hc,hab,hac,hbc,he⟩ := h
  exact ⟨hb,ha,hc,by rw [Nat.gcd_comm,hab],hbc,hac,by omega⟩

theorem prim23 {a b c : Nat} (h : Primitive a b c) : Primitive a c b := by
  obtain ⟨ha,hb,hc,hab,hac,hbc,he⟩ := h
  exact ⟨ha,hc,hb,hac,hab,by rw [Nat.gcd_comm,hbc],by omega⟩

structure Example where
  x : Nat
  y : Nat
  z : Nat
  i : Nat
  j : Nat
  k : Nat

def Example.values (w : Example) : Triple := canon (w.x^w.i) (w.y^w.j) (w.z^w.k)

abbrev Example.valid (w : Example) : Prop :=
  0 < w.x ∧ 0 < w.y ∧ 0 < w.z ∧
  2 ≤ w.i ∧ 2 ≤ w.j ∧ 2 ≤ w.k ∧ Hyper w.i w.j w.k ∧
  (w.x^w.i).gcd (w.y^w.j) = 1 ∧ w.x^w.i + w.y^w.j = w.z^w.k

def known : List Example :=
  [
    ⟨1, 2, 3, 7, 3, 2⟩,
    ⟨2, 7, 3, 5, 2, 4⟩,
    ⟨7, 13, 2, 3, 2, 9⟩,
    ⟨2, 17, 71, 7, 3, 2⟩,
    ⟨3, 11, 122, 5, 4, 2⟩,
    ⟨33, 1549034, 15613, 8, 2, 3⟩,
    ⟨1414, 2213459, 65, 3, 2, 7⟩,
    ⟨9262, 15312283, 113, 3, 2, 7⟩,
    ⟨17, 76271, 21063928, 7, 3, 2⟩,
    ⟨43, 96222, 30042907, 8, 3, 2⟩ ]

def ten : List Triple := known.map Example.values
def Listed (a b c : Nat) : Prop := canon a b c ∈ ten
def Realized (t : Triple) : Prop := ∃ w : Example, w.valid ∧ w.values = t

set_option maxHeartbeats 800000 in
theorem checkKnown : known.all (fun w => decide w.valid) = true := by decide +kernel

theorem ten_count : ten.length = 10 ∧ ten.Nodup := by decide +kernel

theorem listed_realized {t : Triple} (h : t ∈ ten) : Realized t := by
  obtain ⟨w,hw,hv⟩ := List.mem_map.mp h
  exact ⟨w,of_decide_eq_true (List.all_eq_true.mp checkKnown w hw),hv⟩

def Covers (i j k : Nat) : Prop :=
  ∀ x y z : Nat, Primitive (x^i) (y^j) (z^k) → Listed (x^i) (y^j) (z^k)

def Excludes (i j k : Nat) : Prop :=
  ∀ x y z : Nat, ¬ Primitive (x^i) (y^j) (z^k)

theorem Excludes.covers {i j k : Nat} (h : Excludes i j k) : Covers i j k :=
  fun x y z hp => False.elim (h x y z hp)

theorem Covers.swap12 {i j k : Nat} (h : Covers i j k) : Covers j i k := by
  intro x y z hp
  unfold Listed
  rw [canon12]
  exact h y x z (prim12 hp)

theorem Covers.swap23 {i j k : Nat} (h : Covers i j k) : Covers i k j := by
  intro x y z hp
  unfold Listed
  rw [canon23]
  exact h x z y (prim23 hp)

theorem Covers.mult3 {i j d n : Nat} (h : Covers i j d) (hd : d ∣ n) :
    Covers i j n := by
  obtain ⟨m,hm⟩ := hd
  intro x y z hp
  rw [hm, Nat.mul_comm d m, Nat.pow_mul] at hp ⊢
  exact h x y (z^m) hp

/-- The elementary divisibility definition of primality.
The bridge with Mathlib's Nat.Prime is in the separate analytic file. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ m : Nat, 2 ≤ m → m < p → ¬ m ∣ p

abbrev CompositeBase (d : Nat) : Prop :=
  d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 12 ∨ d = 15 ∨ d = 25

def Base23 (d : Nat) : Prop := CompositeBase d ∨ (7 ≤ d ∧ Prime d)

theorem short_products : ∀ i j : Fin 7, 7 ≤ i.val*j.val →
    8 ∣ i.val*j.val ∨ 9 ∣ i.val*j.val ∨ 10 ∣ i.val*j.val ∨
    12 ∣ i.val*j.val ∨ 15 ∣ i.val*j.val ∨ 25 ∣ i.val*j.val := by
  decide +kernel

theorem divisor23 (n : Nat) (hn : 7 ≤ n) : ∃ d, d ∣ n ∧ Base23 d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Prime n
    · exact ⟨n, Nat.dvd_refl n, Or.inr ⟨hn,h⟩⟩
    have he : ∃ m : Nat, 2 ≤ m ∧ m < n ∧ m ∣ n := by
      apply Classical.byContradiction
      intro hh
      exact h ⟨by omega,fun m hm hmn hd => hh ⟨m,hm,hmn,hd⟩⟩
    obtain ⟨m,hm,hmn,hd⟩ := he
    by_cases hm7 : 7 ≤ m
    · obtain ⟨d,hdm,hbase⟩ := ih m hmn hm7
      exact ⟨d,Nat.dvd_trans hdm hd,hbase⟩
    obtain ⟨s,hs⟩ := hd
    have hs0 : 0 < s := by
      by_cases h0 : s = 0
      · simp [h0] at hs
        omega
      · omega
    have hsn : s < n := by
      have a := Nat.mul_le_mul_right s hm
      omega
    by_cases hs7 : 7 ≤ s
    · obtain ⟨d,hds,hbase⟩ := ih s hsn hs7
      exact ⟨d,Nat.dvd_trans hds ⟨m,by rw [hs,Nat.mul_comm]⟩,hbase⟩
    subst n
    rcases short_products ⟨m,by omega⟩ ⟨s,by omega⟩ hn with h8|h9|h10|h12|h15|h25
    · exact ⟨8,h8,Or.inl (by decide)⟩
    · exact ⟨9,h9,Or.inl (by decide)⟩
    · exact ⟨10,h10,Or.inl (by decide)⟩
    · exact ⟨12,h12,Or.inl (by decide)⟩
    · exact ⟨15,h15,Or.inl (by decide)⟩
    · exact ⟨25,h25,Or.inl (by decide)⟩

def Old23 (n : Nat) : Prop :=
  n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=12 ∨ n=15

/-- Independent mathematical inputs, stated for all orderings. -/
structure Inputs : Prop where
  beal : ∀ i j k, 3 ≤ i → 3 ≤ j → 3 ≤ k → Excludes i j k
  four : ∀ n, 5 ≤ n → Covers 2 4 n
  fiveFive : Excludes 2 5 5
  fiveSix : Excludes 2 5 6
  old : ∀ n, Old23 n → Covers 2 3 n
  eleven : Covers 2 3 11
  thirteen : Covers 2 3 13
  high : ∀ p q, 6 ≤ p → 6 ≤ q → Excludes 2 p q
  fiveHigh : ∀ q, 7 ≤ q → Excludes 2 5 q
  twentyFive : Covers 2 3 25
  largePrime : ∀ p, 17 ≤ p → Prime p → Covers 2 3 p

theorem small_prime {p : Nat} (hp : 7 ≤ p) (hu : p < 17) (h : Prime p) :
    p=7 ∨ p=11 ∨ p=13 := by
  have n2 := h.2 2 (by decide) (by omega)
  have n3 := h.2 3 (by decide) (by omega)
  have n5 := h.2 5 (by decide) (by omega)
  omega

theorem all23 (s : Inputs) (n : Nat) (hn : 7 ≤ n) : Covers 2 3 n := by
  obtain ⟨d,hd,hd'⟩ := divisor23 n hn
  refine Covers.mult3 (d:=d) ?_ hd
  rcases hd' with hc|⟨h7,hp⟩
  · by_cases h25 : d=25
    · rw [h25]
      exact s.twentyFive
    · exact s.old d (by unfold Old23; unfold CompositeBase at hc; omega)
  · by_cases h17 : 17 ≤ d
    · exact s.largePrime d h17 hp
    · rcases small_prime h7 (by omega) hp with h|h|h
      · exact s.old d (Or.inl h)
      · rw [h]
        exact s.eleven
      · rw [h]
        exact s.thirteen

theorem all2pq (s : Inputs) (j k : Nat) (hj : 5 ≤ j) (hk : 5 ≤ k) : Covers 2 j k := by
  have h5 : ∀ t, 5 ≤ t → Covers 2 5 t := by
    intro t ht
    by_cases h : t=5
    · rw [h]
      exact s.fiveFive.covers
    by_cases h' : t=6
    · rw [h']
      exact s.fiveSix.covers
    exact (s.fiveHigh t (by omega)).covers
  by_cases h : j=5
  · rw [h]
    exact h5 k hk
  by_cases h' : k=5
  · rw [h']
    exact (h5 j hj).swap23
  exact (s.high j k (by omega) (by omega)).covers

theorem Hyper.swap12 {i j k : Nat} (h : Hyper i j k) : Hyper j i k := by
  unfold Hyper at *
  simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm, Nat.add_comm,
    Nat.add_assoc, Nat.add_left_comm] using h

theorem Hyper.swap23 {i j k : Nat} (h : Hyper i j k) : Hyper i k j := by
  unfold Hyper at *
  simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm, Nat.add_comm,
    Nat.add_assoc, Nat.add_left_comm] using h

theorem lowSecond (s : Inputs) (j k : Nat) (hj : 2 ≤ j) (hu : j ≤ 4)
    (hh : Hyper 2 j k) : Covers 2 j k := by
  have : j=2 ∨ j=3 ∨ j=4 := by omega
  rcases this with h|h|h <;> subst j <;> unfold Hyper at hh <;> simp only [Nat.mul_assoc] at hh
  · omega
  · exact all23 s k (by omega)
  · exact s.four k (by omega)

theorem allSquare (s : Inputs) (j k : Nat) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (hh : Hyper 2 j k) : Covers 2 j k := by
  by_cases h : j ≤ 4
  · exact lowSecond s j k hj h hh
  by_cases h' : k ≤ 4
  · exact (lowSecond s k j hk h' hh.swap23).swap23
  exact all2pq s j k (by omega) (by omega)

theorem allSignatures (s : Inputs) (i j k : Nat) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hk : 2 ≤ k) (hh : Hyper i j k) : Covers i j k := by
  by_cases a : i=2
  · subst i
    exact allSquare s j k hj hk hh
  by_cases b : j=2
  · subst j
    exact (allSquare s i k hi hk hh.swap12).swap12
  by_cases c : k=2
  · subst k
    exact (allSquare s i j hi hj hh.swap23.swap12).swap12.swap23
  exact (s.beal i j k (by omega) (by omega) (by omega)).covers

theorem sum_primitive {a b c : Nat} (ha : 0<a) (hb : 0<b)
    (hab : a.gcd b = 1) (he : a+b=c) : Primitive a b c := by
  subst c
  refine ⟨ha,hb,by omega,hab,?_,?_,Or.inl rfl⟩
  · rw [Nat.add_comm, Nat.gcd_add_self_right, hab]
  · rw [Nat.gcd_add_self_right, Nat.gcd_comm, hab]

theorem classification (s : Inputs) (t : Triple) : Realized t ↔ t ∈ ten := by
  constructor
  · rintro ⟨w,h,rfl⟩
    obtain ⟨x,y,_,i,j,k,hh,hg,he⟩ := h
    exact allSignatures s _ _ _ i j k hh w.x w.y w.z
      (sum_primitive (Nat.pow_pos x) (Nat.pow_pos y) hg he)
  · exact listed_realized

theorem reduction (s : Inputs) :
    ten.Nodup ∧ ten.length = 10 ∧ ∀ t, Realized t ↔ t ∈ ten :=
  ⟨ten_count.2,ten_count.1,classification s⟩

end FC

#print axioms FC.checkKnown
#print axioms FC.ten_count
#print axioms FC.divisor23
#print axioms FC.reduction
