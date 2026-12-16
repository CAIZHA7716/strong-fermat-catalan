import PowerfulValues

set_option autoImplicit false
namespace FC.Multiplicity

theorem scanned : (cubicCheck && Fifth.scan fifthValues 20) = true := by
  native_decide

end FC.Multiplicity
#print axioms FC.Multiplicity.scanned
