import ATGGlobalPlaces
import JetArithmetic

/-! A direct almost-everywhere integrality argument for first jets.
The lift may vary with the place. Only the two integral-error rules
of Jet.Lift are used, so the exceptional set is uniform in the lift. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.ATG.H
open Jet Spectral NumberField Filter

variable {K E : Type} [Field K] [Field E] {v : Val K} {x y z d e : K}
  (j : Lift v E)

def delta (x : K) := j.φ x*j.L x

theorem error_add (hx : Ge v x 0) (hy : Ge v y 0) :
    Ge j.w (delta j (x+y)-(delta j x+delta j y)) 0 := by
  have h := (j.diffSub (x+y) y (hx.add hy) hy).neg
  rw [add_sub_cancel_right] at h
  unfold delta
  convert h using 1
  ring

theorem error_mul (hx : Ge v x 0) (hy : Ge v y 0) :
    Ge j.w (delta j (x*y)-(delta j x*j.φ y+j.φ x*delta j y)) 0 := by
  by_cases hx' : x=0
  · simp only [hx',zero_mul,delta,map_zero,zero_add,sub_zero]
    exact Ge.zero _ _
  by_cases hy' : y=0
  · simp only [hy',mul_zero,delta,map_zero,zero_mul,add_zero,sub_zero]
    exact Ge.zero _ _
  have h := ((hx.map j).mul (hy.map j)).mul (j.logMul _ _ hx' hy')
  unfold delta
  rw [map_mul]
  convert h.down (show (0:ℝ)≤0+0+0 by norm_num) using 1
  ring

structure Chain (v : Val K) (x y d : K) : Prop where
  hy : Ge v y 0
  approx : ∀ {E : Type} [Field E] (j : Lift v E),
    Ge j.w (delta j y-j.φ d*delta j x) 0

structure Regular (v : Val K) (x : K) : Prop where
  ge : Ge v x 0
  diff : ∀ {E : Type} [Field E] (j : Lift v E), Diff j x 0

theorem Regular.chain (h : Regular v y) (x : K) : Chain v x y 0 := by
  refine ⟨h.ge,fun j => ?_⟩
  rw [map_zero,zero_mul,sub_zero]
  exact h.diff j

theorem Chain.id (hx : Ge v x 0) : Chain v x x 1 := by
  refine ⟨hx,fun j => ?_⟩
  rw [map_one,one_mul,sub_self]
  exact Ge.zero _ _

theorem Chain.add (h : Chain v x y d) (k : Chain v x z e) :
    Chain v x (y+z) (d+e) := by
  refine ⟨h.hy.add k.hy,fun j => ?_⟩
  have he := (error_add j h.hy k.hy).add ((h.approx j).add (k.approx j))
  rw [map_add]
  convert he using 1
  ring

theorem Chain.mul (h : Chain v x y d) (k : Chain v x z e) :
    Chain v x (y*z) (d*z+y*e) := by
  refine ⟨(h.hy.mul k.hy).down (by norm_num),fun j => ?_⟩
  have he := ((h.approx j).mul (k.hy.map j)).add ((h.hy.map j).mul (k.approx j))
  have hw := (error_mul j h.hy k.hy).add (he.down (by norm_num))
  rw [map_add,map_mul,map_mul]
  convert hw using 1
  ring

theorem Chain.root (h : Chain v x 0 d) (hd : Eqv v d 0) (hx : Ge v x 0) :
    Regular v x := by
  refine ⟨hx,fun j => ?_⟩
  have he := h.approx j
  rw [show delta j 0=0 by simp [delta],zero_sub] at he
  have hw := he.neg
  rw [neg_neg] at hw
  exact (hw.cancel (hd.map j)).down (by simp)

theorem reg_nat (v : Val K) (a : ℕ) : Regular v (a:K) := by
  refine ⟨?_,fun k => (diff_nat k a).1⟩
  induction a with
  | zero => rw [Nat.cast_zero];exact Ge.zero _ _
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ih.add (val_one v).ge

theorem reg_int (v : Val K) (a : ℤ) : Regular v (a:K) := by
  cases a with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,Int.cast_natCast] using reg_nat v n
  | negSucc n =>
    rw [Int.cast_negSucc]
    have h := reg_nat v (n+1)
    exact ⟨h.ge.neg,fun j => (h.diff j).neg h.ge le_rfl⟩

theorem Regular.unitDiv (h : Regular v x) (k : Regular v y) (hy : Eqv v y 0) :
    Regular v (x/y) := by
  refine ⟨?_,fun j => (h.diff j).unitDiv (k.diff j) h.ge hy le_rfl⟩
  rw [div_eq_mul_inv]
  exact (h.ge.mul hy.inv.ge).down (by norm_num)

end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.Chain.mul
#print axioms FC.Fibre.ATG.H.Chain.root
#print axioms FC.Fibre.ATG.H.reg_int
