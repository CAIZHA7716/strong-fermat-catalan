import Edwards

namespace FC.Forms

theorem all_models_checked : cert=true := by native_decide

theorem covers25 (geo : UniformGeometry23) (ed : EdwardsProjection)
    (h7 : Covers 2 3 7) : Covers 2 3 25 :=
  twenty_five_of_bounds geo (finite25 ed h7 all_models_checked)

end FC.Forms
#print axioms FC.Forms.covers25
