import Ledger

/-!
Conditional numerical height descent for the (2,3,n) branch.
All exponents in this file are integers at least 17. Primality only enters
when the finite FNS sieve is invoked. A,B,C denote the absolute power values.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FC
open Real

def bits23 (n : ℕ) := if n = 17 then 272 else 232

def cost24 : ℝ :=
  log 2064 / 24 + log 2 / 2 + log 3 / 4 - 0.31891

def cost6 : ℝ := log 2 / 2 + log 3 / 4 - 0.42944

def Geo23 (A B C : ℕ) : Prop :=
  (mx A B C ≤ 2*B →
    Nonempty (Ledger B C 17 (1/20) (1/48) (1/6) (37/72) (ht A B C/24 + cost24))) ∧
  (2*B < mx A B C →
    Nonempty (Ledger C B 1 0.17730 0 0 (1/4) (ht A B C/6 + cost6)))

theorem fee24_bound : cost24 + (1/6)*log 2 + (37/72)*log 3 < 1.30043 := by
  have hl : log 2064 ≤ 11*log 2 + 1/128 := by
    have h : (2064:ℝ) = 2^11*(129/128) := by norm_num
    rw [h, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : 0 < (129:ℝ)/128)]
  unfold cost24
  linarith only [hl,log_two_lt_d9,log_three_lt_d9]

theorem fee6_bound : cost6 + (1/4)*log 3 < 0.46645 := by
  unfold cost6
  linarith only [log_two_lt_d9,log_three_lt_d9]

theorem geom23_max {A B C : ℕ} (hp : Primitive A B C)
    (h : 2*B < mx A B C) : mx A B C ≤ 2*C ∧ (A+B=C ∨ B+C=A) := by
  obtain ⟨_,_,_,_,_,_,he⟩ := hp
  unfold mx at *
  omega

theorem height23 {A B z n : ℕ} (hn : 17 ≤ n)
    (hp : Primitive A B (z^n)) (geo : Geo23 A B (z^n)) :
    Box (bits23 n) A B (z^n) := by
  apply ht_bound hp
  by_cases h : mx A B (z^n) ≤ 2*B
  · obtain ⟨book⟩ := geo.1 h
    have ha := book.combine (by decide)
    have hb := half_log hp h
    by_cases h17 : n = 17
    · have ht : lg (z^n) ≤ ht A B (z^n) := lg_le (by unfold mx; omega)
      have hd := rare_bound (z^n) 17
      rw [bits23, ite_eq_left h17]
      norm_num only [Nat.cast_ofNat] at hd ⊢
      linarith only [ha,hb,ht,hd,fee24_bound,log_two_gt_d9]
    · rw [rare_absent z (by decide) (by omega : 17 < n)] at ha
      rw [bits23, ite_eq_right h17]
      norm_num only [Nat.cast_ofNat]
      linarith only [ha,hb,fee24_bound,log_two_gt_d9]
  · obtain ⟨book⟩ := geo.2 (by omega)
    have ha := book.combine (by decide)
    have hb := half_log hp (geom23_max hp (by omega)).1
    have ht : ht A B (z^n) < 88 * log 2 := by
      linarith only [ha,hb,fee6_bound,log_two_gt_d9]
    unfold bits23
    split <;> norm_num only [Nat.cast_ofNat] <;> linarith only [ht,log_two_gt_d9]

theorem cap_prime {A B z n : ℕ} (hz : 2 ≤ z)
    (hbox : Box (bits23 n) A B (z^n)) : n < 232 := by
  by_contra! hu
  have h : bits23 n=232 := by simp [bits23, show n ≠ 17 by omega]
  unfold Box mx at hbox
  rw [h] at hbox
  have hle := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hu).trans
    (Nat.pow_le_pow_left hz n)
  omega

def cCap (n : ℕ) := if n=17 then 65535 else if n=19 then 4739 else 1087
def bCap (n : ℕ) :=
  if n=17 then 1965107320635166833119749738 else 190393885986735454963643

theorem prime_gap {n : ℕ} (hn : 17 ≤ n) (h : Prime n) :
    n = 17 ∨ n = 19 ∨ 23 ≤ n := by
  have h2 := h.2 2 (by decide) (by omega)
  have h3 := h.2 3 (by decide) (by omega)
  omega

theorem range23 {A b z n : ℕ} (hn : 17 ≤ n) (pr : Prime n)
    (hp : Primitive A (b^3) (z^n)) (hbox : Box (bits23 n) A (b^3) (z^n)) :
    z ≤ cCap n ∧ b ≤ bCap n := by
  unfold Box mx at hbox
  have zpos : 0 < z := by
    by_contra! he
    have hz : z=0 := by omega
    have h' := hp.2.2.1
    rw [hz,zero_pow (by omega : n≠0)] at h'
    omega
  have hz : z^n < 2^bits23 n := by omega
  have hb : b^3 < 2^bits23 n := by omega
  constructor
  · rcases prime_gap hn pr with h|h|h
    · subst n
      by_contra! he
      have hx := Nat.pow_le_pow_left he 17
      exact (not_lt_of_ge ((by decide +kernel : 2^bits23 17 ≤ (cCap 17 + 1)^17).trans hx)) hz
    · subst n
      by_contra! he
      have hx := Nat.pow_le_pow_left he 19
      exact (not_lt_of_ge ((by decide +kernel : 2^bits23 19 ≤ (cCap 19 + 1)^19).trans hx)) hz
    · have hn17 : n ≠ 17 := by omega
      have hn19 : n ≠ 19 := by omega
      simp only [cCap, bits23, hn17, hn19, ite_false] at hz ⊢
      by_contra! he
      have hx := (Nat.pow_le_pow_left he 23).trans (Nat.pow_le_pow_right zpos h)
      exact (not_lt_of_ge ((by decide +kernel : (2:ℕ)^232 ≤ (1087 + 1)^23).trans hx)) hz
  · by_contra! he
    have h1 : 2^bits23 n ≤ (bCap n + 1)^3 := by
      unfold bits23 bCap
      split <;> decide +kernel
    exact (not_lt_of_ge (h1.trans (Nat.pow_le_pow_left he 3))) hb

/-- The finite proposition checked externally by the modular sieve.
The magnitude of c^p is checked separately for each p, even inside cCap. -/
def FiniteTrace : Prop := ∀ (p a b c : ℕ), 17 ≤ p → p < 232 → Prime p →
  2 ≤ c → c ≤ cCap p → b ≤ bCap p → c^p < 2^bits23 p →
  ¬ Primitive (a^2) (b^3) (c^p)

def Finite25 : Prop := ∀ a b c : ℕ, Primitive (a^2) (b^3) (c^25) →
    Box 232 (a^2) (b^3) (c^25) → Listed (a^2) (b^3) (c^25)

def UniformGeometry23 : Prop := ∀ n a b c : ℕ, 17 ≤ n →
  Primitive (a^2) (b^3) (c^n) → Geo23 (a^2) (b^3) (c^n)

theorem large_prime_of_bounds (geo : UniformGeometry23) (search : FiniteTrace)
    (h7 : Covers 2 3 7) (n : ℕ) (hn : 17 ≤ n) (pr : Prime n) : Covers 2 3 n := by
  intro a b c hp
  by_cases h : c=1
  · subst c
    simp only [one_pow] at hp ⊢
    simpa only [one_pow] using h7 a b 1 (by simpa only [one_pow] using hp)
  have h2 : 2 ≤ c := by
    have hc := hp.2.2.1
    by_cases z : c=0
    · rw [z,zero_pow (by omega : n≠0)] at hc
      omega
    · omega
  have box := height23 hn hp (geo n a b c hn hp)
  obtain ⟨hcz,hby⟩ := range23 hn pr hp box
  exfalso
  apply search n a b c hn (cap_prime h2 box) pr h2 hcz hby _ hp
  unfold Box mx at box
  omega

theorem twenty_five_of_bounds (geo : UniformGeometry23) (search : Finite25) :
    Covers 2 3 25 := by
  intro a b c hp
  exact search a b c hp (height23 (by decide) hp (geo 25 a b c (by decide) hp))

end FC
#print axioms FC.height23
#print axioms FC.range23
#print axioms FC.large_prime_of_bounds
#print axioms FC.twenty_five_of_bounds
