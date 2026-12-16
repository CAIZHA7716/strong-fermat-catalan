import FifthCore
namespace FC.Fifth
theorem block2 : allSigns shortValues 19 2 = true ∧ allSigns longValues 17 2 = true := by
  native_decide
end FC.Fifth
#print axioms FC.Fifth.block2
