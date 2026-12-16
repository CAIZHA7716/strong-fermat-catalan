import PositiveGain

/-! A single outer layer on [1,5) and an extra layer on [22/15,53/15).
Listed as disjoint segments so the usual height comparison applies. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FC.Thirteen
open Gain

def u : Gain.Profile := [(1,22/15,false),(22/15,53/15,true),(53/15,5,false)]

theorem supported : Positive.Supported u := by
  constructor <;> norm_num [u,Positive.Sorted,Positive.Good,mass]

theorem mass_u : (mass u:ℝ)=6989/5830 := by norm_num [u,mass]

def α : ℝ := (15/22-15/53)/(mass u:ℝ)
def κ : ℝ := 5*α/24
def ρ : ℝ := κ/13

theorem ratio : α=2325/6989 ∧ κ=3875/55912 ∧ ρ=3875/726856 := by
  norm_num [ρ,κ,α,mass_u]

theorem supported_scale : 0<α ∧ 0<κ ∧ 0<ρ := by
  norm_num [ratio.1,ratio.2.1,ratio.2.2]

end FC.Thirteen
#print axioms FC.Thirteen.supported
#print axioms FC.Thirteen.ratio
