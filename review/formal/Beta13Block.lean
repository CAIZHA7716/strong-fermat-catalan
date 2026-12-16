import Beta13Variation

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace FC.Fibre.ATG.H.Six.Beta
open Filter Set HurwitzZeta Complex
open scoped Topology Real

def affineError (s : ℂ) (a x : ℝ) : ℂ := func s x - (x:ℂ)*first s a

variable {s : ℂ} {a x y : ℝ}
theorem error_deriv (s : ℂ) (a : ℝ) (hx : 0<x) :
    HasDerivAt (affineError s a) (first s x-first s a) x := by
  have h : HasDerivAt (fun z : ℝ => (z:ℂ)*first s a) (first s a) x := by
    simpa only [one_mul] using (((hasDerivAt_id' (x:ℂ)).mul_const (first s a)).comp_ofReal)
  exact (func_deriv s hx).sub h

theorem first_change (hs : s ∈ domain) (ha : 1≤a) (hx : x∈Icc a (a+2)) :
    ‖first s x-first s a‖≤24*a^(-(3/2:ℝ)) := by
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=first s) (f':=second s) (a:=a) (b:=a+2)
    (fun t ht => (first_deriv s (by linarith [ht.1])).hasDerivWithinAt)
    (fun t ht => second_le hs ha ht.1) x hx
  have hp : 0≤a^(-(3/2:ℝ)) := by
    have : 0<a := by linarith
    positivity
  linarith only [hb,mul_le_mul_of_nonneg_right hx.2 hp]

theorem error_bound (hs : s ∈ domain) (ha : 1≤a) (hx : a≤x) (hy : y≤a+2) (hxy : x≤y) :
    ‖affineError s a y-affineError s a x‖≤24*a^(-(3/2:ℝ))*(y-x) := by
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=affineError s a) (f':=fun t => first s t-first s a) (a:=x) (b:=y)
    (fun t ht => (error_deriv s a (by linarith [ht.1])).hasDerivWithinAt)
    (fun t ht => first_change hs ha ⟨hx.trans ht.1,ht.2.le.trans hy⟩) y ⟨hxy,le_rfl⟩

theorem block_bound (hs : s ∈ domain) (ha : 1≤a) :
    ‖func s (a+4/3)-func s (a+5/3)+(func s (a+1)-func s a)/3‖ ≤
      16*a^(-(3/2:ℝ)) := by
  have h₁ := error_bound (x:=a+4/3) (y:=a+5/3) hs ha (by linarith) (by linarith) (by linarith)
  have h₂ := error_bound (x:=a) (y:=a+1) hs ha le_rfl (by linarith) (by linarith)
  rw [show func s (a+4/3)-func s (a+5/3)+(func s (a+1)-func s a)/3=
    affineError s a (a+4/3)-affineError s a (a+5/3)+
      (affineError s a (a+1)-affineError s a a)/3 by unfold affineError;push_cast;ring]
  apply (norm_add_le _ _).trans
  rw [norm_sub_rev,norm_div,show ‖(3:ℂ)‖=3 by norm_num]
  linarith only [h₁,h₂]

def pair (n : ℕ) (s : ℂ) := func s (n+1/3)-func s (n+2/3)
def partialSum (n : ℕ) (s : ℂ) := (∑ i ∈ Finset.range (n+2), pair i s)+func s (n+1)/3
def inc (n : ℕ) (s : ℂ) := partialSum (n+1) s-partialSum n s

theorem inc_bound (n : ℕ) (s : ℂ) (hs : s ∈ domain) :
    ‖inc n s‖ ≤ 16*((n:ℝ)+1)^(-(3/2:ℝ)) := by
  unfold inc partialSum
  rw [show n+1+2=n+2+1 by omega,Finset.sum_range_succ,pair]
  push_cast
  rw [show (n:ℝ)+2+1/3=n+1+4/3 by ring,show (n:ℝ)+2+2/3=n+1+5/3 by ring]
  refine le_trans (le_of_eq ?_) (block_bound hs (show (1:ℝ)≤n+1 by simp))
  apply congrArg norm
  ring

theorem inc_summable : Summable (fun n : ℕ => 16*((n:ℝ)+1)^(-(3/2:ℝ))) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr
    (by norm_num : -(3/2:ℝ)< -1))
  simpa using h.mul_left (16:ℝ)


end FC.Fibre.ATG.H.Six.Beta
#print axioms FC.Fibre.ATG.H.Six.Beta.error_deriv
#print axioms FC.Fibre.ATG.H.Six.Beta.first_change
#print axioms FC.Fibre.ATG.H.Six.Beta.error_bound
#print axioms FC.Fibre.ATG.H.Six.Beta.block_bound
#print axioms FC.Fibre.ATG.H.Six.Beta.inc_bound
#print axioms FC.Fibre.ATG.H.Six.Beta.inc_summable
