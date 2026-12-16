import Mathlib.RingTheory.Valuation.Basic
import Basis
import Mathlib.Tactic.LinearCombination

/-! Pole depths directly from the map. The coefficient 64 has
positive valuation at 2, and its order must be SUBTRACTED from m.
One argument handles the primes over 2, 3, and the remaining primes.
We take values in the extended reals so that zeros are allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FC.Poles
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))

def fibre (W j : K) := (W-1)*(9-W)^3=64*j*W^3

theorem profile {W j : K} {w a e m : ℝ}
    (hf : fibre W j) (hj : v j=↑(-m)) (hw : v W=↑w)
    (h9 : v 9=↑a) (h64 : v 64=↑e) (ha : 0≤a) (hm : e<m) :
    w=a+(m-e)/3 ∨ w= -(m-e) := by
  have hv := congrArg v hf
  change v ((W-1)*(9-W)^3) = v (64*j*W^3) at hv
  rw [v.map_mul, v.map_pow, v.map_mul, v.map_mul, v.map_pow, h64, hj, hw,
    ← WithTop.coe_nsmul,← WithTop.coe_add,← WithTop.coe_add] at hv
  have h1 : v 1=↑(0:ℝ) := v.map_one
  rcases lt_or_ge w 0 with hn|hn
  · have hA : v W<v 1 := by rw [hw,h1];exact WithTop.coe_lt_coe.mpr hn
    have hB : v W<v 9 := by rw [hw,h9];exact WithTop.coe_lt_coe.mpr (hn.trans_le ha)
    rw [v.map_sub_eq_of_lt_left hA,v.map_sub_eq_of_lt_right hB,hw,
      ← WithTop.coe_nsmul,← WithTop.coe_add,WithTop.coe_eq_coe] at hv
    simp only [nsmul_eq_mul] at hv
    norm_num only [Nat.cast_ofNat] at hv
    right;linarith only [hv]
  rcases lt_or_ge a w with h|h
  · have hA : v 1<v W := by rw [hw,h1];exact WithTop.coe_lt_coe.mpr (ha.trans_lt h)
    have hB : v 9<v W := by rw [hw,h9];exact WithTop.coe_lt_coe.mpr h
    rw [v.map_sub_eq_of_lt_right hA,v.map_sub_eq_of_lt_left hB,h1,h9,
      ← WithTop.coe_nsmul,← WithTop.coe_add,WithTop.coe_eq_coe] at hv
    simp only [nsmul_eq_mul] at hv
    norm_num only [Nat.cast_ofNat] at hv
    left;linarith only [hv]
  have hx : ↑(0:ℝ) ≤ v (W-1) :=
    v.map_le_sub (by rw [hw];exact WithTop.coe_le_coe.mpr hn) h1.ge
  have hy : (w:WithTop ℝ) ≤ v (9-W) :=
    v.map_le_sub (by rw [h9];exact WithTop.coe_le_coe.mpr h) hw.ge
  have ht := add_le_add hx (nsmul_le_nsmul_right hy 3)
  rw [hv,← WithTop.coe_nsmul,← WithTop.coe_add,WithTop.coe_le_coe] at ht
  exfalso
  linarith only [ht,hm]

theorem above_two (h2 : v 2=↑(1:ℝ)) :
    v 9=↑(0:ℝ) ∧ v 64=↑(6:ℝ) := by
  have h8 : v 8=↑(3:ℝ) := by
    rw [show (8:K)=2^3 by norm_num,v.map_pow,h2,←WithTop.coe_nsmul]
    norm_num
  constructor
  · have h : v 1<v 8 := by rw [v.map_one,h8];exact WithTop.coe_lt_coe.mpr (by norm_num)
    rw [show (9:K)=1+8 by norm_num,v.map_add_eq_of_lt_left h,v.map_one];rfl
  · rw [show (64:K)=2^6 by norm_num,v.map_pow,h2,←WithTop.coe_nsmul]
    norm_num

theorem dyadic {U j : K} {u m : ℝ} (h2 : v 2=↑(1:ℝ)) (hm : 6<m)
    (hf : fibre (U^6) j) (hj : v j=↑(-m)) (hu : v U=↑u) :
    u=(m-6)/18 ∨ u= -(m-6)/6 := by
  have hw : v (U^6)=↑(6*u) := by
    rw [v.map_pow,hu,← WithTop.coe_nsmul,nsmul_eq_mul];norm_num
  obtain ⟨h9,h64⟩ := above_two v h2
  rcases profile v hf hj hw h9 h64 le_rfl hm with h|h
  · left;linarith
  · right;linarith

theorem product_value {x y z t : K} {a b c d u : ℝ}
    (h9 : v 9=↑u) (hprod : x*y*z*t=9^3)
    (hx : v x=↑a) (hy : v y=↑b) (hz : v z=↑c) (ht : v t=↑d) : a+b+c+d=3*u := by
  have h := congrArg v hprod
  rw [v.map_mul,v.map_mul,v.map_mul,v.map_pow,hx,hy,hz,ht,h9,←WithTop.coe_nsmul,
    ←WithTop.coe_add,←WithTop.coe_add,←WithTop.coe_add,WithTop.coe_eq_coe] at h
  simpa [nsmul_eq_mul] using h

theorem product_of_factors {j x y z t : K}
    (hf : ∀ T : K, (T-1)*(9-T)^3-64*j*T^3=-(T-x)*(T-y)*(T-z)*(T-t)) :
    x*y*z*t=9^3 := by
  linear_combination hf 0

theorem counts {x y z t a e m : ℝ} (ha : 0≤a) (hm : e<m) (hp : x+y+z+t=3*a)
    (hx : x=a+(m-e)/3 ∨ x= -(m-e)) (hy : y=a+(m-e)/3 ∨ y= -(m-e))
    (hz : z=a+(m-e)/3 ∨ z= -(m-e)) (ht : t=a+(m-e)/3 ∨ t= -(m-e)) :
    (if x<0 then 1 else 0) + (if y<0 then 1 else 0) +
    (if z<0 then 1 else 0) + (if t<0 then 1 else 0) = (1:ℕ) := by
  have pos : ¬ a+(m-e)/3<0 := by linarith
  have neg : -(m-e)<0 := by linarith
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hz with rfl|rfl <;> rcases ht with rfl|rfl <;>
    first | linarith only [ha,hm,hp] | norm_num [pos,neg,hm]

end FC.Poles
#print axioms FC.Poles.dyadic
#print axioms FC.Poles.counts
