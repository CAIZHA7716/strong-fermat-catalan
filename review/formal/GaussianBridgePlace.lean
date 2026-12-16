import GaussianBridgeModel
import Mathlib.RingTheory.Valuation.Basic

/-! The two Gaussian factors at a normalized finite place. The product
fixes the sum of their orders. A common positive order contradicts
primitivity, so every nonzero order is the full rational order. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Fibre.Gauss
variable {K : Type} [Field K]
abbrev Val (K : Type) [Field K] := AddValuation K (WithTop ℝ)

def ord (v : Val K) (a : K) : ℝ := (v a).untop₀
def At (v : Val K) (q : ℕ) :=
  ∀ n : ℕ, 0<n → v (n:K)=↑(n.factorization q:ℝ)

theorem finite (v : Val K) {a : K} (ha : a≠0) : v a=↑(ord v a) := by
  have h : v a ≠ ⊤ := by
    intro e
    have t := congrArg v (mul_inv_cancel₀ ha)
    rw [v.map_mul,v.map_one,e,top_add] at t
    exact WithTop.coe_ne_top (show (↑(0:ℝ):WithTop ℝ)=⊤ from t.symm)
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp h
  rw [ord,←ht,WithTop.untop₀_coe]

theorem valpow (v : Val K) {a : K} {b : ℝ} (h : v a=↑b) (n : ℕ) :
    v (a^n)=↑((n:ℝ)*b) := by
  rw [v.map_pow,h,←WithTop.coe_nsmul,nsmul_eq_mul]

theorem val_i (v : Val K) {ι : K} (hi : ι^2= -1) : v ι=↑(0:ℝ) := by
  have hn : ι≠0 := by intro h;rw [h] at hi;norm_num at hi
  have h := valpow v (finite v hn) 2
  have ho : v (1:K)=↑(0:ℝ) := v.map_one
  rw [hi,v.map_neg,ho,WithTop.coe_eq_coe] at h
  rw [finite v hn,WithTop.coe_eq_coe]
  norm_num at h
  linarith only [h]

theorem val_zeta (v : Val K) {ζ : K} (hz : ζ^2+ζ+1=0) : v ζ=↑(0:ℝ) := by
  have he : ζ^3=1 := by linear_combination (ζ-1)*hz
  have hn : ζ≠0 := by intro h;rw [h] at he;norm_num at he
  have h := valpow v (finite v hn) 3
  have ho : v (1:K)=↑(0:ℝ) := v.map_one
  rw [he,ho,WithTop.coe_eq_coe] at h
  rw [finite v hn,WithTop.coe_eq_coe]
  norm_num at h
  linarith only [h]

variable {x y z q : ℕ} {v : Val K} {ι : K}

theorem val_two (hv : At v q) :
    v 2=↑(if q=2 then (1:ℝ) else 0) := by
  have h := hv 2 (by decide)
  rw [Nat.prime_two.factorization,Finsupp.single_apply] at h
  simpa [eq_comm] using h

theorem integral_BC (hv : At v q) (hi : ι^2= -1) (hx : 0<x) (hz : 0<z) :
    ↑(0:ℝ) ≤ v (B x z ι) ∧ ↑(0:ℝ) ≤ v (C x z ι) := by
  have hs : ↑(0:ℝ) ≤ v ((z:K)^3) := by
    rw [valpow v (hv z hz) 3,WithTop.coe_le_coe]; positivity
  have ht : ↑(0:ℝ) ≤ v (ι*x) := by
    rw [v.map_mul,val_i v hi,hv x hx,← WithTop.coe_add,WithTop.coe_le_coe]; positivity
  exact ⟨v.map_le_add hs ht,v.map_le_sub hs ht⟩

variable [CharZero K]

theorem ne_BC (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (hi : ι^2= -1) : B x z ι≠0 ∧ C x z ι≠0 := by
  have hn : (↑(y^5:ℕ):K)≠0 := by exact_mod_cast hp.2.1.ne'
  rw [← bc hi he] at hn
  exact ⟨left_ne_zero_of_mul hn,right_ne_zero_of_mul hn⟩

theorem sum_orders (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (hi : ι^2= -1) (hv : At v q) :
    ord v (B x z ι) + ord v (C x z ι) = ((y^5).factorization q:ℝ) := by
  obtain ⟨hb,hc⟩ := ne_BC hp he hi
  have hm := congrArg v (bc hi he)
  rw [v.map_mul,finite v hb,finite v hc,hv _ hp.2.1,
    ← WithTop.coe_add,WithTop.coe_eq_coe] at hm
  exact hm

theorem order_nonneg (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (hi : ι^2= -1) (hv : At v q) :
    0 ≤ ord v (B x z ι) ∧ 0 ≤ ord v (C x z ι) := by
  obtain ⟨hx,hz⟩ := Sums.bases (by decide) hp.1 hp.2.2.1
  obtain ⟨hb,hc⟩ := ne_BC hp he hi
  have h := integral_BC hv hi hx hz
  rw [finite v hb,finite v hc,WithTop.coe_le_coe,WithTop.coe_le_coe] at h
  exact h

theorem units_BC (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (hi : ι^2= -1) (hv : At v q) (h : ¬q∣y^5) :
    ord v (B x z ι) = 0 ∧ ord v (C x z ι) = 0 := by
  have hs := sum_orders hp he hi hv
  rw [Nat.factorization_eq_zero_of_not_dvd h,Nat.cast_zero] at hs
  have hn := order_nonneg hp he hi hv
  constructor <;> linarith only [hs,hn.1,hn.2]

theorem separate (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (hi : ι^2= -1) (hv : At v q) (hq : Nat.Prime q) :
    ord v (B x z ι) = 0 ∨ ord v (C x z ι) = 0 := by
  by_cases h : q∣y^5
  · have h2 : q≠2 := by intro e;subst q;exact (Sums.six_orders hp he).1 h
    have hz : ¬q∣z := by
      intro hz
      have hg := Nat.dvd_gcd h (hz.trans (dvd_pow_self z (by decide : 6≠0)))
      rw [hp.2.2.2.2.2.1] at hg
      exact hq.not_dvd_one hg
    have hz' := (Sums.bases (by decide) hp.1 hp.2.2.1).2
    obtain ⟨hb,hc⟩ := ne_BC hp he hi
    have ht := v.map_add (B x z ι) (C x z ι)
    rw [bc_sum,v.map_mul,val_two hv,ite_eq_right h2,valpow v (hv z hz') 3,
      Nat.factorization_eq_zero_of_not_dvd hz,finite v hb,finite v hc,
      ← WithTop.coe_min,←WithTop.coe_add,WithTop.coe_le_coe] at ht
    have hn := order_nonneg hp he hi hv
    norm_num only [Nat.cast_zero,mul_zero,add_zero] at ht
    exact (min_le_iff.mp ht).imp (fun h => h.antisymm hn.1) (fun h => h.antisymm hn.2)
  · exact Or.inl (units_BC hp he hi hv h).1

theorem full_order (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (hi : ι^2= -1) (hv : At v q) (hq : Nat.Prime q) :
    (ord v (B x z ι)=((y^5).factorization q:ℝ) ∧ ord v (C x z ι)=0) ∨
    (ord v (B x z ι)=0 ∧ ord v (C x z ι)=((y^5).factorization q:ℝ)) := by
  have hs := sum_orders hp he hi hv
  rcases separate hp he hi hv hq with e|e
  · exact Or.inr ⟨e,by linarith⟩
  · exact Or.inl ⟨by linarith,e⟩

end FC.Fibre.Gauss
#print axioms FC.Fibre.Gauss.full_order
