import FifthCore

/-! The integer test needed at 3 in the tenth-power problem. Each
candidate is compared with all e^5 for e<2^23, in all three orders. -/
set_option autoImplicit false
namespace FC.Tenth

def ramified : List ℕ := (List.range 1400).filterMap fun d =>
  if 0<d then some (3^7*d^10) else none

theorem runs : Fifth.scan ramified 20 = true := by
  native_decide

end FC.Tenth
#print axioms FC.Tenth.runs
