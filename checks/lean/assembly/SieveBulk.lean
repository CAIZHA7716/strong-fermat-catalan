import SieveRect
import SieveRows

set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 8192
namespace SFC5.Sieve
theorem bulk1 : region 547 1668 data1=ex1 := by decide +kernel
theorem bulk0 : region 1568 3074 data0=ex0 := by decide +kernel
end SFC5.Sieve
#print axioms SFC5.Sieve.bulk1
#print axioms SFC5.Sieve.bulk0
