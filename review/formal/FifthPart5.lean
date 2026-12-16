import FifthCore
namespace FC.Fifth
theorem block5 : allSigns shortValues 19 5 = true ∧ allSigns longValues 17 5 = true := by
  native_decide
end FC.Fifth
#print axioms FC.Fifth.block5
