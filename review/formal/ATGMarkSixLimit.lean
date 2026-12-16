import ATGMarkSixQ
import ATGMarkSixStirling

/-! The null-trace requirement is reduced to the single mod-three Dirichlet identity. The bounded remainders and elementary part tend to zero unconditionally. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Filter Topology

theorem U_limit : Tendsto (fun L : ℕ => U (6*L)) atTop (𝓝 0) := by
  have hc := tailC_pos
  have he := error_limit.const_mul ((1800+10*tailC)*2)
  rw [mul_zero] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [Real.norm_eq_abs]
  refine (U_bound (dvd_mul_right 6 L)).trans ?_
  have hh := H_range (show 0<6*L by omega)
  have hs : (L:ℝ)≤((6*L:ℕ):ℝ)+1 := by
    exact_mod_cast show L ≤ 6*L+1 by omega
  rw [mul_assoc,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (div_le_div_of_nonneg_left hh.1 (by positivity) hs).trans
    (div_le_div_of_nonneg_right hh.2 (by positivity))

theorem E_limit : Tendsto (fun L : ℕ => E (6*L)) atTop (𝓝 0) := by
  have h := error_zero (f:=fun L => H₀ (6*L)*(ρ (6*L)-ell))
    (fun _ hL => ρ_product_bound hL)
  have he := ((((((ρ_limit.const_mul (2*ell-G)).sub (Q_limit.const_mul 2)).const_mul 5).add
    (ρ_limit.const_mul ell)).add (b_limit.mul ρ_limit)).add (h.const_mul 5))
  have hl : 5*((2*ell-G)*ell-2*(ell^2/2-ell*eulerMascheroniConstant))+
      ell*ell+(5*(log (2*π)-eulerMascheroniConstant)-6*ell)*ell+5*0=0 := by
    unfold G
    ring
  rw [hl] at he
  refine he.congr' ?_
  filter_upwards with L
  unfold E
  ring

def residual (L : ℕ) := (G+3*ratio)*beta L+derivTerm L

theorem odd_exact (L : ℕ) :
    G*Y (6*L)+Z (6*L)+6*J (6*L) =
      4*residual (2*L)+3*residual L+2*log 2*(beta L-beta (2*L)) := by
  rw [Y_decomp,Z_decomp,J_decomp,ratio₁_eq,residual,residual]
  ring

theorem odd_limit (h : BetaIdentity) :
    Tendsto (fun L : ℕ => G*Y (6*L)+Z (6*L)+6*J (6*L)) atTop (𝓝 0) := by
  obtain ⟨b,z,hb,hz,he⟩ := h
  have hr : Tendsto residual atTop (𝓝 0) := by
    have hh := (hb.const_mul (G+3*ratio)).add hz
    change (G+3*ratio)*b+z=0 at he
    rw [he] at hh
    exact hh
  have hd := dilate (by decide : 0<2)
  have hu := (((hr.comp hd).const_mul 4).add (hr.const_mul 3)).add
    ((hb.sub (hb.comp hd)).const_mul (2*log 2))
  simp only [mul_zero,add_zero,sub_self] at hu
  exact hu.congr' (Eventually.of_forall fun L => (odd_exact L).symm)

theorem W_limit (h : BetaIdentity) :
    Tendsto (fun L : ℕ => Trace.W (6*L-1)) atTop (𝓝 0) := by
  have hh := (((odd_limit h).add U_limit).add E_limit).div_const 2
  simp only [add_zero,zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  linarith only [energy_split hL]

theorem small (h : BetaIdentity) : Trace.Small := by
  intro ε hε
  have he := (W_limit h).abs.eventually (gt_mem_nhds
    (show |(0:ℝ)|<ε/6 by rw [abs_zero]; positivity))
  obtain ⟨L,hL,hh⟩ := ((eventually_gt_atTop 0).and he).exists
  exact ⟨6*L-1,by omega,hh⟩

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.E_limit
#print axioms FC.Fibre.ATG.H.Six.U_limit
#print axioms FC.Fibre.ATG.H.Six.odd_limit
#print axioms FC.Fibre.ATG.H.Six.W_limit
#print axioms FC.Fibre.ATG.H.Six.small
