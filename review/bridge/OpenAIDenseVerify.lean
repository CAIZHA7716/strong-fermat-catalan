module

/-
Adapted from OpenAI, openai/math, Apache-2.0 (see ../LICENSE.openai-math).
lean/OAI/NumberTheory/Beal/Edwards/Verify.lean at d8a83e95f2784780115951f4e26343f0de305676.
Modified for a necessary condition for a nonunit powerful integer in the degree-five coordinate,
an ordinary square as the third summand and a larger search box.
-/

public import OpenAIDenseSearch

/-!
# Run the checker in the kernel

See Form for context/credits.
-/

public section

namespace OAI.NumberTheory.Beal.Edwards.Dense.Search

set_option Elab.async false
set_option maxHeartbeats 13000000

theorem zero_verified : loop 300 (fun i => zeroCase (i+1)) = true := by decide +kernel

theorem nonzero_verified : loop 768 (fun i => nonzeroCase (i+1)) = true := by decide +kernel

end OAI.NumberTheory.Beal.Edwards.Dense.Search
