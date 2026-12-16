import ThirteenCost

/-! A spectral profile for the C comparison. The entries are consecutive
intervals with orders 1,2,1. All gains use the original fixed weight. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section
namespace FC.Thirteen.Dual
open Gain Real Fees FeeBridge

set_option maxRecDepth 6800

def spectrum : Profile := [(1,11/10,false),(11/10,11/4,true),(11/4,4,false)]
def bands : List Fees.Interval := [(1/4,4/11,1),(4/11,10/11,2),(10/11,1,1)]

theorem supported : Positive.Supported spectrum := by
  constructor <;> norm_num [spectrum,Positive.Sorted,Positive.Good,Gain.mass]

theorem mass : (Gain.mass spectrum:ℝ)=57/44 := by norm_num [spectrum,Gain.mass]

theorem matches_bands : FeeBridge.Match spectrum bands := by
  refine ⟨?_,?_,?_,supported.mass_pos⟩
  · norm_num [rev,toSeg,spectrum,bands]
  · norm_num [FeeBridge.Good,bands,Proper]
  · norm_num [FeeBridge.Sorted,bands]

theorem ordS : 2.049738 < value (short spectrum (13/2) (11/2) 3.322) := by
  have h := single (t:=short spectrum (13/2) (11/2) 3.322) (a:=2.049738) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem ordL : 0.219065 < value (long spectrum (13/6) (7/6) 0.625) := by
  have h := single (t:=long spectrum (13/6) (7/6) 0.625) (a:=0.219065) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem twoS : 1.1127 < value (short spectrum (9/2) (5/2) 1.839) := by
  have h := single (t:=short spectrum (9/2) (5/2) 1.839) (a:=1.1127) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem twoL : 0.0327 < value (long spectrum (13/6) (1/6) 0.103) := by
  have h := single (t:=long spectrum (13/6) (1/6) 0.103) (a:=0.0327) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem triS : 1.30 < value (short spectrum 5 3 2.207) := by
  have h := single (t:=short spectrum 5 3 2.207) (a:=1.30) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem triL : 0.1308 < value (long spectrum (8/3) (2/3) 0.412) := by
  have h := single (t:=long spectrum (8/3) (2/3) 0.412) (a:=0.1308) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem moreS : 0.162 < value (short spectrum (1/2) (1/2) 0.259) := by
  have h := single (t:=short spectrum (1/2) (1/2) 0.259) (a:=0.162) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem moreL : 0.022 < value (long spectrum (1/6) (1/6) 0.0655) := by
  have h := single (t:=long spectrum (1/6) (1/6) 0.0655) (a:=0.022) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.matches_bands
#print axioms FC.Thirteen.Dual.ordS
#print axioms FC.Thirteen.Dual.ordL
#print axioms FC.Thirteen.Dual.twoS
#print axioms FC.Thirteen.Dual.twoL
#print axioms FC.Thirteen.Dual.triS
#print axioms FC.Thirteen.Dual.triL
#print axioms FC.Thirteen.Dual.moreS
#print axioms FC.Thirteen.Dual.moreL
