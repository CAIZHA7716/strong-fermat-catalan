import Joint13
import ThirteenRules

/-! Supply the three chart rules with the slightly rounded constants
used in the global account. -/
set_option autoImplicit false
namespace FC.Thirteen

theorem jointRules : Rules where
  two0 h hy hd := (by norm_num : (0.008:ℝ)≤0.0081094).trans (h.two0 hy hd)
  two3 h hy hd := (by norm_num : (0.188:ℝ)≤0.1885203).trans (h.two3 hy hd)
  three h hy hd hh := by linarith only [h.three hy hd hh]

end FC.Thirteen
#print axioms FC.Thirteen.jointRules
