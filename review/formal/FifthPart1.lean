import FifthCore
namespace FC.Fifth
theorem block1 : allSigns shortValues 19 1 = true ∧ allSigns longValues 17 1 = true := by
  native_decide
end FC.Fifth
#print axioms FC.Fifth.block1
