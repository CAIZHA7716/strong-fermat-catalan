import HeightPQ
/-!
An alternative descent. The input allows worse dyadic costs. Its paper
derivation needs no reversed pair and no positive-weight two-plus-two
estimate. The large and small envelopes are 2^56 and 2^115 respectively.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FC
open Real

def LooseF (A B C : ℕ) :=
  Data12 A B C 0.10 (1/12) 0.217 (5/36) (-0.31891)

def LooseW (A B C : ℕ) :=
  Data12 A B C 0.10274 (1/15) 0.222 (8/45) (-0.39133)

theorem log15_bounds : -1.9 < log (3/20) ∧ log (3/20) < -1.89 := by
  have h1 := log_frac_lt (a:=20) (b:=3) (n:=23) (k:=63)
    (by decide) (by decide) (by decide +kernel)
  have h2 := log_frac_gt (a:=20) (b:=3) (n:=11) (k:=30)
    (by decide) (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at h1 h2
  have h3 : log (3/20) = -log (20/3) := by rw [← log_inv,inv_div]
  constructor <;> linarith only [h1,h2,h3,log_two_lt_d9,log_two_gt_d9]

theorem log85_lower : -0.164 < log (17/20) := by
  have h := log_frac_lt (a:=20) (b:=17) (n:=17) (k:=4)
    (by decide) (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at h
  have h' : log (17/20) = -log (20/17) := by rw [← log_inv,inv_div]
  linarith only [h,h',log_two_lt_d9]

theorem surface15 {τ z : ℝ} (s : Surface τ z) (ht : τ ≤ 3/20) :
    log z / 2 < 0.2575 := by
  have hz := surface_cap s (a:=1672/1000) (b:=0.532) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by norm_num)
  have h := log_frac_lt (a:=1672) (b:=1000) (n:=31) (k:=23)
    (by decide) (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at h
  have hz0 : 0 < z := by linarith [s.2.1]
  linarith only [h,log_le_log hz0 hz,log_two_lt_d9]

theorem ge85 {A B C : ℕ} (hp : Primitive A B C) (h : τ A B C < 3/20) :
    ht A B C + log (17/20) ≤ lg B := by
  have hm : 0 < (mx A B C:ℝ) := by exact_mod_cast mxpos hp
  have hval := hp.2.2.2.2.2.2
  have hs : (mx A B C:ℝ) ≤ B + (C:ℝ) := by
    exact_mod_cast (by unfold mx; omega : mx A B C ≤ B+C)
  unfold τ at h
  rw [div_lt_iff₀ hm] at h
  have hv : (mx A B C:ℝ)*(17/20) ≤ B := by linarith
  have hg := log_le_log (by positivity) hv
  rw [log_mul hm.ne' (by norm_num)] at hg
  exact hg

theorem loose_high {A B C : ℕ} (hp : Primitive A B C) (hb : C ≤ B)
    (g : LooseF A B C) (hr : rare C 5=0) : Box 56 A B C := by
  apply ht_bound hp
  obtain ⟨z,s,h⟩ := derive12 g
  rw [hr] at h
  unfold K12 at h
  norm_num only [Nat.cast_ofNat]
  obtain ⟨hb',hm|ht⟩ := larger_properties hp hb
  · have h1 := surface_all s (tau_one hp)
    have he : ht A B C = lg B := by unfold ht; rw [hm]
    linarith only [h,h1,he,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]
  · have h1 := surface_half s ht
    linarith only [h,h1,hb',log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

theorem loose_seven {A B C : ℕ} (hp : Primitive A B C) (hb : C ≤ B)
    (w : LooseW A B C) (rev : Exceptional C ∨ Fdata A C B 0.09274)
    (hr : rare B 5=0) : Box 115 A B C := by
  apply ht_bound hp
  norm_num only [Nat.cast_ofNat]
  by_contra! hbig
  obtain ⟨hb',_⟩ := larger_properties hp hb
  obtain ⟨z,s,r⟩ := derive12 w
  unfold K12 at r
  rcases rev with hex|hrev
  · have h1 := surface_all s (tau_one hp)
    have h2 := rare_at_three hex
    linarith only [r,h1,h2,hbig,hb',log_three_lt_d9,log_two_gt_d9,log_two_lt_d9]
  · have h1 := Fcoarse (prim23 hp) hrev
    have hs : ht A C B=ht A B C := by unfold ht; rw [mxswap]
    rw [hs,hr] at h1
    have htau : τ A B C < 3/20 := by
      by_contra! hc
      have h2 := log_le_log (by norm_num : (0:ℝ)<3/20) hc
      linarith only [tau_log hp,h1,h2,log15_bounds.1,hbig,log_two_gt_d9]
    have h2 := surface15 s htau.le
    have h3 := log_le_log s.1 htau.le
    have h4 := rare_bound C 5
    norm_num only [Nat.cast_ofNat] at h4
    linarith only [r,h2,h3,h4,hbig,tau_log hp,ge85 hp htau,
      log15_bounds.2,log85_lower,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

structure LooseGeometryPQ : Prop where
  big : ∀ x y z p q : ℕ, 6 ≤ p → 6 ≤ q → z^q ≤ y^p →
      Primitive (x^2) (y^p) (z^q) → LooseF (x^2) (y^p) (z^q)
  five : ∀ x y z q : ℕ, 7 ≤ q → z^q ≤ y^5 →
      Primitive (x^2) (y^5) (z^q) → Fdata (x^2) (y^5) (z^q) 0.09274
  nine : ∀ x y z q : ℕ, 9 ≤ q → y^5 ≤ z^q →
      Primitive (x^2) (y^5) (z^q) → F9data (x^2) (z^q) (y^5)
  seven : ∀ x y z q : ℕ, 7 ≤ q → q ≤ 8 → y^5 ≤ z^q →
      Primitive (x^2) (y^5) (z^q) → LooseW (x^2) (z^q) (y^5) ∧
        (Exceptional (y^5) ∨ Fdata (x^2) (y^5) (z^q) 0.09274)

def wideBits5 (q : ℕ) := if 9 ≤ q then 100 else 115

theorem wide_high (g : LooseGeometryPQ) {x y z p q : ℕ}
    (hp : 6 ≤ p) (hq : 6 ≤ q) (h : Primitive (x^2) (y^p) (z^q)) :
    Box 56 (x^2) (y^p) (z^q) := by
  by_cases hb : z^q ≤ y^p
  · exact loose_high h hb (g.big x y z p q hp hq hb h) (rare_absent z (by decide) hq)
  · have hrev := prim23 h
    have hb' : y^p ≤ z^q := by omega
    have hs := loose_high hrev hb' (g.big x z y q p hq hp hb' hrev)
      (rare_absent y (by decide) hp)
    unfold Box at *
    rw [mxswap]
    exact hs

theorem wide_five (g : LooseGeometryPQ) {x y z q : ℕ}
    (hq : 7 ≤ q) (h : Primitive (x^2) (y^5) (z^q)) :
    Box (wideBits5 q) (x^2) (y^5) (z^q) := by
  by_cases hb : z^q ≤ y^5
  · have hs := five_larger h hb (g.five x y z q hq hb h)
      (rare_absent z (by decide) (by omega))
    have he : 92 ≤ wideBits5 q := by unfold wideBits5; split <;> decide
    exact hs.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he)
  have hb' : y^5 ≤ z^q := by omega
  have hr := prim23 h
  unfold Box
  rw [mxswap]
  by_cases h9 : 9 ≤ q
  · rw [wideBits5,ite_eq_left h9]
    exact nine_larger hr hb' (g.nine x y z q h9 hb' h)
  · rw [wideBits5,ite_eq_right h9]
    obtain ⟨w,rev⟩ := g.seven x y z q hq (by omega) hb' h
    exact loose_seven hr hb' w rev (rare_absent z (by decide) (by omega))

end FC
#print axioms FC.loose_seven
#print axioms FC.wide_high
#print axioms FC.wide_five
