import ZeroGainBase

/-! Slot counts, obtained on the interiors of the partition from
the same positive-frequency profiles as the isolated integral. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FC.Zero
open Gain

theorem f2a : Slots f 2 1 2 2 2 0 := by
  intro u hu hv
  norm_num [orderAt,f]
  grind

theorem f3a : Slots f 3 1 (4/3) 2 2 0 := by
  intro u hu hv
  norm_num [orderAt,f]
  grind

theorem f3b : Slots f 3 (4/3) 3 2 0 0 := by
  intro u hu hv
  norm_num [orderAt,f]
  grind

theorem w2a : Slots w 2 1 (6/5) 1 2 0 := by
  intro u hu hv
  norm_num [orderAt,w]
  grind

theorem w2b : Slots w 2 (6/5) (3/2) 2 2 0 := by
  intro u hu hv
  norm_num [orderAt,w]
  grind

theorem w2c : Slots w 2 (3/2) 2 2 1 0 := by
  intro u hu hv
  norm_num [orderAt,w]
  grind

theorem w3a : Slots w 3 1 (6/5) 1 1 0 := by
  intro u hu hv
  norm_num [orderAt,w]
  grind

theorem w3b : Slots w 3 (6/5) (4/3) 2 1 0 := by
  intro u hu hv
  norm_num [orderAt,w]
  grind

theorem w3c : Slots w 3 (4/3) 3 2 0 0 := by
  intro u hu hv
  norm_num [orderAt,w]
  grind

theorem d42a : Slots d4 2 1 2 2 1 0 := by
  intro u hu hv
  norm_num [orderAt,d4]
  grind

theorem d43a : Slots d4 3 1 (4/3) 2 1 0 := by
  intro u hu hv
  norm_num [orderAt,d4]
  grind

theorem d43b : Slots d4 3 (4/3) 2 2 0 0 := by
  intro u hu hv
  norm_num [orderAt,d4]
  grind

theorem d43c : Slots d4 3 2 3 1 0 0 := by
  intro u hu hv
  norm_num [orderAt,d4]
  grind

theorem d52a : Slots d5 2 1 (5/4) 2 1 1 := by
  intro u hu hv
  norm_num [orderAt,d5]
  grind

theorem d52b : Slots d5 2 (5/4) 2 2 1 0 := by
  intro u hu hv
  norm_num [orderAt,d5]
  grind

theorem d53a : Slots d5 3 1 (5/3) 2 1 0 := by
  intro u hu hv
  norm_num [orderAt,d5]
  grind

theorem d53b : Slots d5 3 (5/3) 2 2 0 0 := by
  intro u hu hv
  norm_num [orderAt,d5]
  grind

theorem d53c : Slots d5 3 2 3 1 0 0 := by
  intro u hu hv
  norm_num [orderAt,d5]
  grind

theorem f32a : Slots f3 2 1 (3/2) 2 2 0 := by
  intro u hu hv
  norm_num [orderAt,f3]
  grind

theorem f32b : Slots f3 2 (3/2) 2 2 0 0 := by
  intro u hu hv
  norm_num [orderAt,f3]
  grind

end FC.Zero
#print axioms FC.Zero.w2b
#print axioms FC.Zero.d52a
