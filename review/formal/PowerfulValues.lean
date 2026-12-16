import FifthCore

/- A positive powerful integer is r²s³. We use the larger list that allows
   arbitrary s and does not require the representation to be unique. -/
set_option autoImplicit false
namespace FC.Multiplicity

def values (bits e : ℕ) : List ℕ :=
  ((List.range (width bits (3*e))).filter fun s => decide (0<s)).flatMap fun s =>
    let t := s^(3*e)
    ((List.range (width bits (2*e))).filterMap fun r =>
      let n := r^(2*e)*t
      if 0<n ∧ n<2^bits then some n else none)

def cubicValues : List ℕ := values 56 3 ++ values 56 4 ++ values 56 5
def fifthValues : List ℕ := values 115 4 ++ values 115 5

def cubicCheck : Bool :=
  let t := (powers 56 6 56).eraseDups
  cubicValues.all fun b => t.all fun c => pairOK b c

end FC.Multiplicity
