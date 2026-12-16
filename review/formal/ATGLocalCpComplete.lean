import ATGLocalCp

/-! q-adic completeness of the integer ring follows from metric
completeness of ℂ_q and the exact radii of principal congruences. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.ATG.Local.Cp
open Filter Topology
variable {q : ℕ} [Fact q.Prime]

theorem radius :
    Tendsto (fun n : ℕ => ‖(q:ℂ_[q])‖^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_q_lt

theorem complete : IsAdicComplete (I q) (O q) where
  haus' := by
    intro x hx
    apply inj
    rw [← dist_eq_zero]
    exact le_antisymm (ge_of_tendsto' radius (fun n => close_iff.mp (hx n))) dist_nonneg
  prec' := by
    intro f hf
    have hu : CauchySeq (fun n => incl q (f n)) := by
      apply Metric.cauchySeq_iff'.mpr
      intro ε hε
      obtain ⟨N,hN⟩ := (radius (q:=q) |>.eventually (gt_mem_nhds hε)).exists
      refine ⟨N,fun n hn => ?_⟩
      rw [dist_comm]
      exact (close_iff.mp (hf hn)).trans_lt hN
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hu
    have hl : ‖x‖≤1 := le_of_tendsto' hx.norm (fun n => le_one (f n))
    obtain ⟨z,hz⟩ := int_of_le hl
    refine ⟨z,fun n => close_iff.mpr ?_⟩
    rw [hz]
    apply le_of_tendsto (tendsto_const_nhds.dist hx)
    exact (eventually_ge_atTop n).mono (fun m hm => close_iff.mp (hf hm))

scoped instance completeO : IsAdicComplete (Ideal.span {(q:O q)}) (O q) := complete

end FC.Fibre.ATG.Local.Cp
#print axioms FC.Fibre.ATG.Local.Cp.complete
