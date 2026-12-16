import ThirteenProfile

/-! Lower bounds for the isolated columns on the 24-point cover at 13.
All weights, including the increment, are rational. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
noncomputable section
namespace FC.Thirteen
open Gain

def regular := avg (short u 3 2 1.209) (long u 3 2 0.796)
def dyadic := avg (short u 2 1 0.646) (long u 2 1 0.459)
def tri := at3 (short u (3/2) (1/2) 0.402) (long u (5/2) (3/2) 0.629)
def increment := avg (short u 1 1 (1.209/3)) (long u 1 1 (0.796/3))

theorem regular_lb : 0.581928 < regular := by
  have h := avg_gt (s:=short u 3 2 1.209) (t:=long u 3 2 0.796)
    (a:=0.581928) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
    Rat.cast_mul, Rat.cast_inv, regular, dyadic, tri, increment] at h ⊢
  exact h

theorem dyadic_lb : 0.318 < dyadic := by
  have h := avg_gt (s:=short u 2 1 0.646) (t:=long u 2 1 0.459)
    (a:=0.318) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
    Rat.cast_mul, Rat.cast_inv, regular, dyadic, tri, increment] at h ⊢
  exact h

theorem tri_lb : 0.514 < tri := by
  have h := at3_gt (s:=short u (3/2) (1/2) 0.402) (t:=long u (5/2) (3/2) 0.629)
    (a:=0.514) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
    Rat.cast_mul, Rat.cast_inv, regular, dyadic, tri, increment] at h ⊢
  exact h

theorem inc_lb : 0.195 < increment := by
  have h := avg_gt (s:=short u 1 1 (1.209/3)) (t:=long u 1 1 (0.796/3))
    (a:=0.195) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
    Rat.cast_mul, Rat.cast_inv, regular, dyadic, tri, increment] at h ⊢
  exact h

end FC.Thirteen
#print axioms FC.Thirteen.regular_lb
#print axioms FC.Thirteen.dyadic_lb
#print axioms FC.Thirteen.tri_lb
#print axioms FC.Thirteen.inc_lb
