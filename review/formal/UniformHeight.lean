import DiffRun
import Dihedral
import FourSumRun
import GaussianRun

/-!
A common descent for the 4th and 6th power families. The external analytic
inputs are given separately for the four maps. Integer splitting, dyadic
multiplicities on the dihedral cover, choices of maps, numerical descent and
all finite searches are internal.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FC.Uniform
open Real Factors Diff

def rate (n : ℕ) : ℝ := if n=6 then 0.1 else 0.10440
def quarticData (n A B C : ℕ) :=
  Data12 A B C (rate n) 0 (5/12) (5/36) (-0.31891)

def twoFee (m g : ℕ) : ℝ :=
  if g=1 then 1/3+0.10009 else if m=4 then 1/6 else 7/24

def Xdata (m g A B C : ℕ) := Nonempty (Ledger A B 1 0.10009 0 (twoFee m g) (5/36)
    (ht A B C/12 + 0.368 + log 3/4 - 0.31891))

structure Geometry : Prop where
  quartic : ∀ n z g d e u v, 6 ≤ n → Pair n (z^2) g d e u v →
    quarticData n ((3-g)*z^2) (max d e) (min d e)
  eight : ∀ x z y n : ℕ, 7 ≤ n → Primitive (x^2) (z^4) (y^n) → x^2+z^4=y^n →
    Nonempty (Ledger (y^n) (z^4) 1 0.13194 0 (1/4) 0
      (ht (x^2) (z^4) (y^n)/8 + log 2 - 0.42605))
  xcover : ∀ m z g d e u v, (m=4 ∨ m=5) → Pair m (z^3) g d e u v →
    (m=4 → d+e=(3-g)*z^3) → mx ((3-g)*z^3) d e ≤ 2*((3-g)*z^3) →
    Xdata m g ((3-g)*z^3) d e
  dcover : ∀ z g d e u v, Pair 5 (z^3) g d e u v →
    2*((3-g)*z^3) < mx ((3-g)*z^3) d e →
    Nonempty (Dihedral ((3-g)*z^3) (max d e) (min d e))
  gaussian : ∀ x y z : ℕ, Primitive (x^2) (y^5) (z^6) → x^2+z^6=y^5 →
    (0.13092+0.05329-1/6)*(lg (y^5)/2) ≤
      (1/4+7/78)*log 3 + (2/3+1/39)*log 2 - 0.256040

theorem ordered {A d e : ℕ} (hp : Primitive A d e) :
    Primitive A (max d e) (min d e) ∧ mx A (max d e) (min d e) = mx A d e := by
  constructor
  · rcases le_total d e with h|h
    · rw [max_eq_right h, min_eq_left h]
      exact prim23 hp
    · rw [max_eq_left h, min_eq_right h]
      exact hp
  · unfold mx
    omega

theorem quartic_box {n A B C : ℕ} (hp : Primitive A B C) (hb : C ≤ B)
    (g : quarticData n A B C) : Box (fourBits n) A B C := by
  apply ht_bound hp
  obtain ⟨z,s,h⟩ := derive12 g
  unfold K12 rate at h
  unfold fourBits
  obtain ⟨hb',hm|ht⟩ := larger_properties hp hb
  · have h1 := surface_all s (tau_one hp)
    have he : ht A B C = lg B := by unfold ht; rw [hm]
    split <;> rename_i hn <;> simp only [hn,ite_true,ite_false,Nat.cast_ofNat] at h ⊢ <;>
      linarith only [h,h1,he,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]
  · have h1 := surface_half s ht
    split <;> rename_i hn <;> simp only [hn,ite_true,ite_false,Nat.cast_ofNat] at h ⊢ <;>
      linarith only [h,h1,hb',log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

theorem four_difference (geo : Geometry) {n z g d e u v : ℕ} (hn : 6 ≤ n)
    (hp : Pair n (z^2) g d e u v) : False := by
  obtain ⟨hs,he⟩ := ordered hp.prim
  have r := quartic_box hs (by omega) (geo.quartic _ _ _ _ _ _ _ hn hp)
  unfold Box at r
  rw [he] at r
  exact four_closed hn hp r

theorem four_sum (geo : Geometry) {x z y n : ℕ} (hn : 7 ≤ n)
    (hp : Primitive (x^2) (z^4) (y^n)) (he : x^2+z^4=y^n) : False := by
  obtain ⟨s⟩ := geo.eight x z y n hn hp he
  have h := s.combine (by decide)
  have h1 : ht (x^2) (z^4) (y^n) = lg (y^n) := by
    unfold ht
    rw [show mx (x^2) (z^4) (y^n) = y^n by unfold mx; omega]
  apply Four.sum_closed hn hp he
  apply ht_bound hp
  norm_num only [Nat.cast_ofNat]
  linarith only [h,h1,log_two_gt_d9,log_two_lt_d9]

theorem cube_four (geo : Geometry) {z g d e u v : ℕ}
    (hp : Pair 4 (z^3) g d e u v) (hs : d+e=(3-g)*z^3) : False := by
  have hm : mx ((3-g)*z^3) d e = (3-g)*z^3 := by unfold mx;omega
  obtain ⟨s⟩ := geo.xcover _ _ _ _ _ _ _ (Or.inl rfl) hp (fun _ => hs) (by omega)
  have h := s.combine (by decide)
  have h1 : ht ((3-g)*z^3) d e = lg ((3-g)*z^3) := by unfold ht; rw [hm]
  apply six4_closed hp _ hs
  apply ht_bound hp.prim
  rcases hp.gcdCase with rfl|rfl <;> norm_num [twoFee,sixBits] at h h1 ⊢ <;>
    linarith only [h,h1,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

theorem cube_five (geo : Geometry) {z g d e u v : ℕ}
    (hp : Pair 5 (z^3) g d e u v) : False := by
  apply six5_closed hp
  by_cases big : mx ((3-g)*z^3) d e ≤ 2*((3-g)*z^3)
  · obtain ⟨s⟩ := geo.xcover _ _ _ _ _ _ _ (Or.inr rfl) hp (by simp) big
    have h := s.combine (by decide)
    have h1 := half_log hp.prim big
    apply ht_bound hp.prim
    rcases hp.gcdCase with rfl|rfl <;> norm_num [twoFee,sixBits] at h h1 ⊢ <;>
      linarith only [h,h1,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  obtain ⟨s⟩ := geo.dcover z g d e u v hp (by omega)
  have h1 := dihedral_bound s (pair_admissible hp)
  have hr := hp.prim.2.2.2.2.2.2
  have hm : mx ((3-g)*z^3) d e = max d e := by unfold mx at *; omega
  have hc : mx ((3-g)*z^3) d e ≤ 2*min d e := by unfold mx at *; omega
  have h2 := half_log hp.prim hc
  have h3 : ht ((3-g)*z^3) d e = lg (max d e) := by unfold ht;rw [hm]
  unfold ht at h1
  rw [(ordered hp.prim).2] at h1
  have hsmall : ht ((3-g)*z^3) d e < 63*log 2 := by
    unfold ht at h2 h3 ⊢
    linarith only [h1,h2,h3,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  apply ht_bound hp.prim
  have h63 : 63 ≤ sixBits 5 g := by
    simp only [sixBits,show (5:ℕ)≠4 by decide,ite_false];split <;> decide
  exact hsmall.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast h63)
    (by linarith only [log_two_gt_d9]))


theorem gaussian (geo : Geometry) {x y z : ℕ}
    (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5) : False := by
  have h := geo.gaussian x y z hp he
  have h1 : ht (x^2) (y^5) (z^6) = lg (y^5) := by
    unfold ht
    rw [show mx (x^2) (y^5) (z^6) = y^5 by unfold mx; omega]
  have hb : Box 100 (x^2) (y^5) (z^6) := by
    apply ht_bound hp
    norm_num only [Nat.cast_ofNat]
    linarith only [h,h1,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  apply gaussian_sound gaussian_checked hp he
  unfold Box mx at hb
  omega

end FC.Uniform
#print axioms FC.Uniform.quartic_box
#print axioms FC.Uniform.cube_five
#print axioms FC.Uniform.gaussian
