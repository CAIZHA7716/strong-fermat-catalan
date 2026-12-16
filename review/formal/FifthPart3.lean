import FifthCore
namespace FC.Fifth
theorem block3 : allSigns shortValues 19 3 = true ∧ allSigns longValues 17 3 = true := by
  native_decide
end FC.Fifth
#print axioms FC.Fifth.block3
