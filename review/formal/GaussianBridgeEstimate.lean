import GaussianBridgeFlag
import GaussianBridgeAverage
import Offers
import ZeroGain

/-! From local spectrum data to a per-prime gain. The two active
weights are never charged at the same place. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace FC.Fibre.Gauss
open Gain Sums

def shortPay (m : ℝ) := paid d5 (m/2) (3*m/10) (21*m/100) (3/4)
def longPay (m : ℝ) := paid d5 (m/2) (3*m/10) (4*m/25) (1/12)

theorem paid_slope {m : ℝ} (hm : 0≤m) {a b : ℚ} (ha : 0<a) (hb : 0<b) :
    value (charge d5 (1/2) (3/10) a b)*m ≤
    paid d5 (m/2) (3*m/10) (m*a) b := by
  have hp : Admissible d5 := by norm_num [Admissible,d5]
  have h := line_integral (P:=d5) hp (by decide +kernel) (c:=0) (d:=0) (u:=0)
    (e:=1/2) (r:=3/10) (by norm_num) le_rfl (fun _ => le_rfl)
    (by norm_num) ha hb hm
  have hz : value (charge d5 0 0 0 b)=0 := by simp [value,charge]
  simp only [hz,zero_add,Rat.cast_zero] at h
  push_cast at h
  rw [mul_comm _ m,show m/2=m*(1/2) by ring,show 3*m/10=m*(3/10) by ring]
  exact h

theorem short_slope {m : ℝ} (hm : 0≤m) : shortG*m≤shortPay m := by
  have h := paid_slope hm (a:=0.21) (b:=3/4) (by norm_num) (by norm_num)
  unfold shortPay
  rw [show 21*m/100=m*((0.21:ℚ):ℝ) by norm_num;ring,show (3/4:ℝ)=((3/4:ℚ):ℝ) by norm_num]
  exact h

theorem long_slope {m : ℝ} (hm : 0≤m) : longG*m≤longPay m := by
  have h := paid_slope hm (a:=0.16) (b:=1/12) (by norm_num) (by norm_num)
  unfold longPay
  rw [show 4*m/25=m*((0.16:ℚ):ℝ) by norm_num;ring,show (1/12:ℝ)=((1/12:ℚ):ℝ) by norm_num]
  exact h

variable {K : Type} [Field K] {x y z q : ℕ} {v : Val K} {g : ℝ}

/-- Local first-coefficient and pivot input, before any height adjustment.
At the wild prime 2 select the row by the two actual depths.
At a good prime the determinant depths, mark primitivity and the
admissible derivative inequality are supplied by the caller. -/
def Query (f : Frame K x z) (v : Val K) (q : ℕ) (g : ℝ) : Prop :=
  if q=2 then
    let a := ord v (1+f.r)
    let b := ord v (1-f.r)
    ((a=1/2 ∧ b=1/2) → Zero.Valid d5 2 0 (-1) g) ∧
    (((a=1 ∧ 3≤b) ∨ (b=1 ∧ 3≤a)) → Zero.Valid d5 2 0 (-(1/3)) g)
  else if q=3 then
    (ord v (B x z f.ι)=0 ∧ ord v (C x z f.ι)=0) → Zero.Valid d5 3 0 (-(1/2)) g
  else
    ((ord v (B x z f.ι)=0 ∧ ord v (C x z f.ι)=0) → Zero.Valid d5 q 0 0 g) ∧
    ∀ m : ℝ, 5≤m → 3*m/10 ≤ m/2-1 →
      (ord v (B x z f.ι)=m → Touch f v 1 (m/2) → shortPay m≤g) ∧
      (ord v (C x z f.ι)=m → Touch f v (-1) (m/2) → longPay m≤g)

variable [CharZero K]

theorem two (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v 2) (h : Query f v 2 g) :
    lowerG 2 ((y^5).factorization 2) ((z^6).factorization 2) ≤
    g + credit 2 ((z^6).factorization 2) := by
  simp only [Query,ite_true] at h
  simp only [lowerG,ite_true,credit,zzero]
  rcases dyadic_sides hp he f hv with ⟨hk,e,r⟩|⟨hk,e⟩
  · rw [ite_eq_left hk,ite_eq_left hk]
    linarith only [Zero.d5_two (h:=1) (by norm_num) (h.1 ⟨e,r⟩)]
  · have h1 : 1≤(z.factorization 2:ℝ) := by exact_mod_cast hk
    have hx := h.2 (e.imp (fun h => ⟨h.1,by linarith only [h.2,h1]⟩)
      (fun h => ⟨h.1,by linarith only [h.2,h1]⟩))
    rw [ite_eq_right hk.ne',ite_eq_right hk.ne']
    linarith only [Zero.d5_two (h:=1/3) (by norm_num) hx]

theorem three (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v 3) (h : Query f v 3 g) :
    lowerG 3 ((y^5).factorization 3) ((z^6).factorization 3) ≤
    g + credit 3 ((z^6).factorization 3) := by
  simp only [Query,show (3:ℕ)≠2 by decide,ite_false,ite_true] at h
  simp only [lowerG,credit,show (3:ℕ)≠2 by decide,ite_false,ite_true,add_zero]
  exact Zero.d5_three (by norm_num) (h (units_BC hp he f.hi hv (Sums.six_orders hp he).2))

theorem good (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v q) (hq : Nat.Prime q) (h2 : q≠2) (h3 : q≠3)
    (h : Query f v q g) :
    shortG * ord v (B x z f.ι) + longG * ord v (C x z f.ι) ≤
      g + credit q ((z^6).factorization q) := by
  simp only [Query,h2,h3,ite_false] at h
  simp only [credit,h2,ite_false,add_zero]
  by_cases hd : q∣y^5
  · have he5 := hq.factorization_pos_of_dvd hp.2.1.ne' hd
    have h5 : 5≤((y^5).factorization q:ℝ) := by
      have hh : 5≤(y^5).factorization q := by
        rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at he5 ⊢
        omega
      exact_mod_cast hh
    have h0 : 0<((y^5).factorization q:ℝ) := by linarith only [h5]
    have hm := h.2 _ h5 (by linarith only [h5])
    rcases full_order hp he f.hi hv hq with ⟨hb,hc⟩|⟨hb,hc⟩
    · rw [hb,hc,mul_zero,add_zero]
      exact (short_slope h0.le).trans (hm.1 hb (short_touch hp he f hv h2 h3 hb hc h0))
    · rw [hb,hc,mul_zero,zero_add]
      exact (long_slope h0.le).trans (hm.2 hc (long_touch hp he f hv h2 h3 hb hc h0))
  · have h0 := units_BC hp he f.hi hv hd
    rw [h0.1,h0.2,mul_zero,mul_zero,add_zero]
    exact Zero.no_loss (by exact_mod_cast hq.two_le) (h.1 h0)

theorem prime_gain (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (s : System K x y z) (h : q∈s.p.S) (g : ℕ → ℕ → ℝ)
    (hg : ∀ t∈s.p.above q, Query s.f (s.v q t) q (g q t)) :
    lowerG q ((y^5).factorization q) ((z^6).factorization q) ≤
      weighted s.p (fun q t => g q t + s.save q t) q := by
  by_cases h2 : q=2
  · subst q
    rw [← weighted_const s.p h (lowerG 2 _ _)]
    exact weighted_le s.p h (fun t ht => two hp he s.f (s.atPrime 2 h t ht) (hg t ht))
  by_cases h3 : q=3
  · subst q
    rw [← weighted_const s.p h (lowerG 3 _ _)]
    exact weighted_le s.p h (fun t ht => three hp he s.f (s.atPrime 3 h t ht) (hg t ht))
  simp only [lowerG,h2,h3,ite_false]
  rw [←weighted_slope hp he s h shortG longG]
  exact weighted_le s.p h
    (fun t ht => good hp he s.f (s.atPrime q h t ht) (s.p.prime q h) h2 h3 (hg t ht))

end FC.Fibre.Gauss
#print axioms FC.Fibre.Gauss.prime_gain
