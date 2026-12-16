import Refined23

/-! Sharper bounds, still conditional on the two geometric applications.
In the 24-point case the natural parameter is max(B,C), not max(A,B,C). -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FC.Refined
open Real

def bits (n : ℕ) : ℕ := if n=17 then 258 else 221

theorem weaken {A B C : ℕ} (s : Data24 B C) :
    Nonempty (Ledger B C 17 (1/20) (1/48) (1/6) (37/72) (ht A B C/24+cost24)) := by
  obtain ⟨s⟩ := s
  refine ⟨⟨s.S,s.supportB,s.supportC,s.two,s.three,s.g,?_,?_⟩⟩
  · apply s.comparison.trans
    have hm : lg (max B C) ≤ ht A B C := lg_le (by unfold mx; omega)
    have hl := log_le_log (by norm_num : (0:ℝ)<1249) (by norm_num : (1249:ℝ)≤2064)
    unfold K cost24
    linarith only [hm,hl]
  · intro q hq
    linarith only [s.localBound q hq,Nat.cast_nonneg (α:=ℝ) (B.factorization q)]

theorem geometry23 (src : Sources23) : UniformGeometry23 := by
  intro n a b c hn hp
  constructor
  · intro h
    exact weaken (read24 src hn hp h)
  · intro h
    have h1 := (geom23_max hp h).1
    exact read6 src hn hp (by omega)

theorem largeB {B c n : ℕ} (hn : 17 ≤ n) (h : c^n ≤ B)
    (s : Data24 B (c^n)) : lg B < (bits n:ℝ)*log 2 := by
  obtain ⟨s⟩ := s
  have ha := s.combine (by decide)
  rw [max_eq_left h] at ha
  by_cases h17 : n=17
  · have hd := rare_bound (c^n) 17
    simp only [bits,h17,ite_true] at *
    norm_num only [Nat.cast_ofNat] at hd ⊢
    linarith only [ha,hd,lg_le h,boundK,log_two_gt_d9]
  · rw [rare_absent c (by decide) (by omega : 17<n)] at ha
    simp only [bits,h17,ite_false]
    norm_num only [Nat.cast_ofNat]
    linarith only [ha,boundK,log_two_gt_d9]

theorem precise_log (src : Sources23) {a b c n : ℕ} (hn : 17≤n)
    (hp : Primitive (a^2) (b^3) (c^n)) :
    lg (max (b^3) (c^n)) < (bits n:ℝ)*log 2 := by
  have he := hp.2.2.2.2.2.2
  rcases le_or_gt (c^n) (b^3) with h|h
  · rw [max_eq_left h]
    exact largeB hn h (read24 src hn hp (by unfold mx;omega))
  · obtain ⟨s⟩ := read6 src hn hp h
    have ha := s.combine (by decide)
    have hb := half_log (u:=c^n) hp (by unfold mx;omega)
    have hl : lg (max (b^3) (c^n)) ≤ ht (a^2) (b^3) (c^n) := lg_le (by unfold mx;omega)
    have ht : ht (a^2) (b^3) (c^n) < 88 * log 2 := by
      linarith only [ha,hb,fee6_bound,log_two_gt_d9]
    unfold bits
    split <;> norm_num only [Nat.cast_ofNat] <;> linarith only [hl,ht,log_two_gt_d9]

theorem precise (src : Sources23) {a b c n : ℕ} (hn : 17≤n)
    (hp : Primitive (a^2) (b^3) (c^n)) :
    max (b^3) (c^n) < 2^bits n ∧ Box (bits n+1) (a^2) (b^3) (c^n) := by
  have h := precise_log src hn hp
  have hm : (0:ℝ) < (max (b^3) (c^n):ℕ) := by
    have := hp.2.1
    exact_mod_cast (show 0<max (b^3) (c^n) by omega)
  unfold lg at h
  rw [← log_pow] at h
  have he := (log_lt_log_iff hm (by positivity : (0:ℝ)<2^bits n)).mp h
  have hu : max (b^3) (c^n) < 2^bits n := by exact_mod_cast he
  refine ⟨hu,?_⟩
  have := hp.2.2.2.2.2.2
  unfold Box mx
  rw [pow_succ 2 (bits n)]
  omega

def capZ (n : ℕ) := if n=17 then 37031 else if n=19 then 3172 else 780
def capB (n : ℕ) := if n=17 then 77371252455336267181195263 else 14992579045373282113035

theorem precise_range (src : Sources23) {a b c n : ℕ} (hn : 17 ≤ n) (pr : Prime n)
    (hp : Primitive (a^2) (b^3) (c^n)) (hc : 2 ≤ c) :
    n < 221 ∧ c ≤ capZ n ∧ b ≤ capB n := by
  have h := (precise src hn hp).1
  have hz : c^n < 2^bits n := by omega
  have hb : b^3 < 2^bits n := by omega
  refine ⟨?_,?_,?_⟩
  · by_contra! hu
    rw [show bits n=221 by simp [bits, show n≠17 by omega]] at hz
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hu).trans
      (Nat.pow_le_pow_left hc n))) hz
  · rcases prime_gap hn pr with h|h|h
    · subst n
      by_contra! he
      exact (not_lt_of_ge ((by decide +kernel : 2^bits 17 ≤ (capZ 17 + 1)^17).trans
        (Nat.pow_le_pow_left he 17))) hz
    · subst n
      by_contra! he
      exact (not_lt_of_ge ((by decide +kernel : 2^bits 19 ≤ (capZ 19 + 1)^19).trans
        (Nat.pow_le_pow_left he 19))) hz
    · simp only [capZ, bits, show n≠17 by omega, show n≠19 by omega, ite_false] at hz ⊢
      by_contra! he
      have hx := (Nat.pow_le_pow_left he 23).trans (Nat.pow_le_pow_right (by omega : 0<c) h)
      exact (not_lt_of_ge ((by decide +kernel : (2:ℕ)^221 ≤ (780+1)^23).trans hx)) hz
  · by_contra! he
    have h1 : 2^bits n ≤ (capB n+1)^3 := by unfold bits capB; split <;> decide +kernel
    exact (not_lt_of_ge (h1.trans (Nat.pow_le_pow_left he 3))) hb

end FC.Refined
#print axioms FC.Refined.geometry23
#print axioms FC.Refined.precise
#print axioms FC.Refined.precise_range
