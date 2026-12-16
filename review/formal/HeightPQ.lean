import Arch
/-!
The twelve-point cover. The conditional inputs are the local factors,
the archimedean surface equation and the prime-by-prime ledgers.
Finite sums, choosing the larger term, the rational exception,
reversing the measured term, and the final logarithmic bounds are proved.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FC
open Real

def τ (A B C : ℕ) : ℝ := (C:ℝ)/mx A B C

def Data12 (A B C : ℕ) (r μ L₂ L₃ fee : ℝ) : Prop :=
  ∃ z, Surface (τ A B C) z ∧
       Nonempty (Ledger B C 5 r μ L₂ L₃ (ht A B C/12 + log z/2 + log 3/4 + fee))

def Fdata (A B C : ℕ) (r : ℝ) :=
  Data12 A B C r (1/12) (1/6) (5/36) (-0.31891)

def F9data (A B C : ℕ) :=
  Data12 A B C 0.10918 (1/12) 0.202 (5/36) (-0.31891)

def Wdata (A B C : ℕ) :=
  Data12 A B C 0.10274 (1/15) (3/20) (8/45) (-0.39133)

def K12 (u v f : ℝ) := log 3/4 + f + u*log 2 + v*log 3

theorem derive12 {A B C : ℕ} {r μ u v f : ℝ} (h : Data12 A B C r μ u v f) :
    ∃ z, Surface (τ A B C) z ∧
      r*lg B ≤ ht A B C/12 + log z/2 + μ*rare C 5 + K12 u v f := by
  obtain ⟨z,s,⟨book⟩⟩ := h
  refine ⟨z,s,?_⟩
  unfold K12
  linarith only [book.combine (by decide)]

theorem mxswap (A B C : ℕ) : mx A C B=mx A B C := by
  unfold mx
  omega

theorem tau_one {A B C : ℕ} (hp : Primitive A B C) : τ A B C ≤ 1 := by
  unfold τ
  have hm : 0 < (mx A B C:ℝ) := by exact_mod_cast mxpos hp
  rw [div_le_iff₀ hm,one_mul]
  exact_mod_cast (by unfold mx; omega : C ≤ mx A B C)

theorem tau_log {A B C : ℕ} (hp : Primitive A B C) :
    lg C = ht A B C + log (τ A B C) := by
  have hm : 0 < (mx A B C:ℝ) := by exact_mod_cast mxpos hp
  have hc : 0 < (C:ℝ) := by exact_mod_cast hp.2.2.1
  unfold lg ht τ
  rw [log_div hc.ne' hm.ne']
  unfold lg
  ring

theorem larger_properties {A B C : ℕ} (hp : Primitive A B C) (hb : C ≤ B) :
    ht A B C ≤ lg B + log 2 ∧ (mx A B C=B ∨ τ A B C ≤ 1/2) := by
  have hval := hp.2.2.2.2.2.2
  constructor
  · exact half_log hp (by unfold mx; omega)
  by_cases h : mx A B C=B
  · exact Or.inl h
  right
  have hm : 0 < (mx A B C:ℝ) := by exact_mod_cast mxpos hp
  have h2 : 2*C ≤ mx A B C := by unfold mx at *; omega
  have hh : 2*(C:ℝ) ≤ mx A B C := by exact_mod_cast h2
  unfold τ
  rw [div_le_iff₀ hm]
  linarith

theorem ge79 {A B C : ℕ} (hp : Primitive A B C) (h : τ A B C < 21/100) :
    ht A B C + log (79/100) ≤ lg B := by
  have hm : 0 < (mx A B C:ℝ) := by exact_mod_cast mxpos hp
  have hval := hp.2.2.2.2.2.2
  have hs : (mx A B C:ℝ) ≤ B + (C:ℝ) := by
    exact_mod_cast (by unfold mx; omega : mx A B C ≤ B+C)
  unfold τ at h
  rw [div_lt_iff₀ hm] at h
  have hv : (mx A B C:ℝ)*(79/100) ≤ B := by linarith
  have hg := log_le_log (by positivity) hv
  rw [log_mul hm.ne' (by norm_num)] at hg
  exact hg

theorem Fcoarse {A B C : ℕ} {r : ℝ} (hp : Primitive A B C) (g : Fdata A B C r) :
    r*lg B ≤ ht A B C/12 + rare C 5 / 12 + 0.57044 := by
  obtain ⟨z,s,h⟩ := derive12 g
  have h1 := surface_all s (tau_one hp)
  unfold K12 at h
  linarith only [h,h1,log_two_lt_d9,log_three_lt_d9]

theorem big_pair {A B C : ℕ} (hp : Primitive A B C) (hb : C ≤ B)
    (g : Fdata A B C 0.10000) (hr : rare C 5=0) : Box 53 A B C := by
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

theorem five_larger {A B C : ℕ} (hp : Primitive A B C) (hb : C ≤ B)
    (g : Fdata A B C 0.09274) (hr : rare C 5=0) : Box 92 A B C := by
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

theorem nine_larger {A B C : ℕ} (hp : Primitive A B C) (hb : C ≤ B)
    (g : F9data A B C) : Box 100 A B C := by
  apply ht_bound hp
  obtain ⟨z,s,h⟩ := derive12 g
  have hr := rare_bound C 5
  have hc : lg C ≤ ht A B C := lg_le (by unfold mx; omega)
  unfold K12 at h
  norm_num only [Nat.cast_ofNat] at hr ⊢
  obtain ⟨hb',hm|ht⟩ := larger_properties hp hb
  · have h1 := surface_all s (tau_one hp)
    have he : ht A B C = lg B := by unfold ht; rw [hm]
    linarith only [h,h1,he,hr,hc,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]
  · have h1 := surface_half s ht
    linarith only [h,h1,hb',hr,hc,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

def Exceptional (C : ℕ) : Prop :=
  ∀ q ∈ C.primeFactors, C.factorization q=5 → q=3

theorem seven_larger {A B C : ℕ} (hp : Primitive A B C) (hb : C ≤ B)
    (g : Fdata A B C 0.10440) (w : Wdata A B C)
    (rev : Exceptional C ∨ Fdata A C B 0.09274)
    (hr : rare B 5=0) : Box 110 A B C := by
  apply ht_bound hp
  norm_num only [Nat.cast_ofNat]
  by_contra! hbig
  obtain ⟨hb',_⟩ := larger_properties hp hb
  rcases rev with hex|hrev
  · have h1 := Fcoarse hp g
    have h2 := rare_at_three hex
    linarith only [h1,h2,hbig,hb',log_three_lt_d9,log_two_gt_d9,log_two_lt_d9]
  · have h1 := Fcoarse (prim23 hp) hrev
    have hs : ht A C B=ht A B C := by unfold ht; rw [mxswap]
    rw [hs,hr] at h1
    have htau : τ A B C < 21/100 := by
      by_contra! hc
      have h2 := log_le_log (by norm_num : (0:ℝ)<21/100) hc
      linarith only [tau_log hp,h1,h2,log21_bounds.1,hbig,log_two_gt_d9]
    obtain ⟨z,s,r⟩ := derive12 w
    have h2 := surface_small s htau.le
    have h3 := log_le_log s.1 htau.le
    have h4 := rare_bound C 5
    norm_num only [Nat.cast_ofNat] at h4
    unfold K12 at r
    linarith only [r,h2,h3,h4,hbig,tau_log hp,ge79 hp htau,
      log21_bounds.2,log79_lower,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

/-- Geometric content that remains external. For a≥6, b≥6 the larger
term is placed first. Only the stated ordering needs to be supplied. -/
structure UniformGeometryPQ : Prop where
  big : ∀ x y z p q : ℕ, 6 ≤ p → 6 ≤ q → z^q ≤ y^p →
      Primitive (x^2) (y^p) (z^q) → Fdata (x^2) (y^p) (z^q) 0.10000
  five : ∀ x y z q : ℕ, 7 ≤ q → z^q ≤ y^5 →
      Primitive (x^2) (y^5) (z^q) → Fdata (x^2) (y^5) (z^q) 0.09274
  nine : ∀ x y z q : ℕ, 9 ≤ q → y^5 ≤ z^q →
      Primitive (x^2) (y^5) (z^q) → F9data (x^2) (z^q) (y^5)
  seven : ∀ x y z q : ℕ, 7 ≤ q → q ≤ 8 → y^5 ≤ z^q →
      Primitive (x^2) (y^5) (z^q) →
      Fdata (x^2) (z^q) (y^5) 0.10440 ∧ Wdata (x^2) (z^q) (y^5) ∧
      (Exceptional (y^5) ∨ Fdata (x^2) (y^5) (z^q) 0.09274)

def bits5 (q : ℕ) := if 9 ≤ q then 100 else 110

theorem height_high (g : UniformGeometryPQ) {x y z p q : ℕ}
    (hp : 6 ≤ p) (hq : 6 ≤ q) (h : Primitive (x^2) (y^p) (z^q)) :
    Box 53 (x^2) (y^p) (z^q) := by
  by_cases hb : z^q ≤ y^p
  · exact big_pair h hb (g.big x y z p q hp hq hb h) (rare_absent z (by decide) hq)
  · have hrev := prim23 h
    have hb' : y^p ≤ z^q := by omega
    have hs := big_pair hrev hb' (g.big x z y q p hq hp hb' hrev) (rare_absent y (by decide) hp)
    unfold Box at *
    rw [mxswap]
    exact hs

theorem height_five (g : UniformGeometryPQ) {x y z q : ℕ}
    (hq : 7 ≤ q) (h : Primitive (x^2) (y^5) (z^q)) :
    Box (bits5 q) (x^2) (y^5) (z^q) := by
  by_cases hb : z^q ≤ y^5
  · have hs := five_larger h hb (g.five x y z q hq hb h)
      (rare_absent z (by decide) (by omega))
    have he : 92 ≤ bits5 q := by unfold bits5; split <;> decide
    exact hs.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he)
  have hb' : y^5 ≤ z^q := by omega
  have hr := prim23 h
  unfold Box
  rw [mxswap]
  by_cases h9 : 9 ≤ q
  · rw [bits5,ite_eq_left h9]
    exact nine_larger hr hb' (g.nine x y z q h9 hb' h)
  · rw [bits5,ite_eq_right h9]
    obtain ⟨f,w,rev⟩ := g.seven x y z q hq (by omega) hb' h
    exact seven_larger hr hb' f w rev (rare_absent z (by decide) (by omega))

end FC
#print axioms FC.seven_larger
#print axioms FC.height_high
#print axioms FC.height_five
