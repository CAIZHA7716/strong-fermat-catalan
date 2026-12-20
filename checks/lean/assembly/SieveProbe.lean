import SieveMask
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 4096
namespace SFC5.Sieve

theorem check173 : check false 173 20622873077654829777017601266254355419831793269664479=true := by
  decide +kernel

theorem check131 : check true 131 3272289307962656777426031063526786258342=true := by
  decide +kernel

end SFC5.Sieve
#print axioms SFC5.Sieve.check173
#print axioms SFC5.Sieve.check131
