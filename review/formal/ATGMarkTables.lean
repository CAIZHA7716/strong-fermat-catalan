import ATGMarkGridPower

/-! All rank-two sums needed by the finite-stage transfer are genuine
summable families. Rational marks are included. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.ATG.H
open Jet Spectral Filter FeeBridge NumberField
variable {K : Type} [Field K] [NumberField K] {X Y : K} {P : Gain.Profile}
  {N : ℕ} {T : Atlas K}

theorem Data.regular_at_almost_all (d : Data X Y) (hn : X≠0 ∨ Y≠0) :
    ∀ᶠ v : Site K in cofinite, Regular (val v) (d.y v) := by
  rcases hn with hx|hy
  · filter_upwards [eventually_regular X,eventually_regular Y,eventually_unit hx]
      with v hX hY hu
    exact chart_regular hX hY hu (d.unit v) (d.a v) (d.b v) (d.det v) (d.chart v)
  filter_upwards [eventually_regular X,eventually_regular Y,eventually_unit hy]
    with v hX hY hu
  obtain ⟨c,hc,ha,hb⟩ := d.chart v
  apply chart_regular hY hX hu (d.unit v) (d.a v).swap (d.b v).swap _
    ⟨c,hc,hb,ha⟩
  simp only [Prod.fst_swap,Prod.snd_swap]
  rcases d.det v with h|h
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

theorem Data.all_gain (d : Data X Y) (h : Local.Presented T)
    (hs : Positive.Supported P) (hn : X≠0 ∨ Y≠0) :
    Summable (fun v => mass v*d.localGain T P v) := by
  have hw : ∀ᶠ v in cofinite, d.w v=0 := eventually_cofinite.mpr d.support
  apply summable_of_hasFiniteSupport
  apply (eventually_cofinite (p:=fun v => mass v*d.localGain T P v=0)).mp
  filter_upwards [large,hw,d.regular_at_almost_all hn] with v h₅ hz hy
  obtain ⟨E,inst,j,A,ringA,domA,p,hr⟩ := h (rational v) v.1.prop (label v) (label_mem v)
  have he : Regular (Finite.val K (rational v) (label v)) (d.y v) := by
    rw [label_val]
    exact hy
  obtain ⟨r,_,hD,ht⟩ := hr (d.y v) he.ge
  have hd : Ge j.w r.D 0 := by rw [hD];exact he.diff j
  rw [Data.localGain,hz,idle hs hd ht v.1.prop h₅,mul_zero]

def arch (g : Metric) (X Y : K) :=
  (∑ φ : K →+* ℂ,Real.log ‖applied g (φ X) (φ Y)‖)/(Module.finrank ℚ K:ℝ)

def adjust (X Y : K) (v : Site K) :=
  mass v*(min (val v X) (val v Y)).untop₀*lg (rational v)

theorem adjust_sum (g : Metric) (X Y : K) :
    HasSum (adjust X Y) (arch g X Y-projective g X Y) := by
  let f (w : FinitePlace K) := Real.log (max (w X) (w Y))
  have hs : Summable f := summable_of_hasFiniteSupport (Finite.pair_finite K X Y)
  have he : adjust X Y=fun v => -f (Finite.allPlaces K v)/(Module.finrank ℚ K:ℝ) := by
    funext v
    exact Finite.log_pair K v.1 v.2 X Y
  rw [he]
  have hh := (((Finite.allPlaces K).summable_iff.mpr hs).hasSum.neg).div_const
    (Module.finrank ℚ K:ℝ)
  have hEq := (Finite.allPlaces K).tsum_eq f
  rw [Function.comp_def] at hh
  rw [hEq] at hh
  rw [arch,projective,add_div,sub_add_cancel_left,←neg_div]
  exact hh

theorem trace_charge_zero {q : ℕ} (hq : N+1≤q) : oneCharge (Trace.pieces N) q=0 := by
  have hz (k : ℕ) : Hcontact (Trace.pieces N) ((q^(k+1):ℕ):ℝ)=0 := by
    have hp : (N:ℝ)+1≤((q^(k+1):ℕ):ℝ) := by
      exact_mod_cast hq.trans (Nat.le_self_pow (by omega : k+1≠0) q)
    have he (z : ℝ) :
        orderAt (Trace.pieces N) z*orderAt (Trace.pieces N) (z/((q^(k+1):ℕ):ℝ)) / z^2=0 := by
      rw [Trace.at_pieces,Trace.at_pieces]
      by_cases h : z∈Set.Ico 1 ((N:ℝ)+1)
      · have hu : z/((q^(k+1):ℕ):ℝ)<1 := (div_lt_one (by linarith)).mpr (h.2.trans_le hp)
        rw [Grid.trace_out N _ (fun hv => hu.not_ge hv.1),mul_zero,zero_div]
      rw [Grid.trace_out N z h,zero_mul,zero_div]
    simp only [Hcontact,he,MeasureTheory.integral_zero]
  simp only [oneCharge,hz,tsum_zero,zero_mul]

def traceContact (N : ℕ) (v : Site K) := mass v*oneCharge (Trace.pieces N) (rational v)

theorem traceContact_sum (K : Type) [Field K] [NumberField K] (N : ℕ) :
    HasSum (traceContact (K:=K) N) (charges (Trace.pieces N)) := by
  have hf : Function.HasFiniteSupport (traceContact (K:=K) N) := by
    apply finite _ (Finset.range (N+1))
    intro v hv
    rw [traceContact,trace_charge_zero (le_of_not_gt
      (fun h => hv (Finset.mem_range.mpr h))),mul_zero]
  have hh := collect_sum (show Summable _ from summable_of_hasFiniteSupport hf)
  have he : collect (traceContact (K:=K) N) =
      fun q : ℕ => if q.Prime then oneCharge (Trace.pieces N) q else 0 := by
    funext q
    by_cases h : q.Prime
    · rw [collect,dite_eq_left h,ite_eq_left h]
      change (∑ z : Finite.Over K ⟨q,h⟩, Finite.mass K ⟨q,h⟩ z*
        oneCharge (Trace.pieces N) q) = _
      rw [←Finset.sum_mul]
      exact (congrArg (fun t : ℝ => t * oneCharge (Trace.pieces N) q)
        (Finite.sum_mass K ⟨q,h⟩)).trans (one_mul _)
    rw [collect,dite_eq_right h,ite_eq_right h]
  rw [he] at hh
  change HasSum (traceContact (K:=K) N)
    (∑' q : ℕ,if q.Prime then oneCharge (Trace.pieces N) q else 0)
  rw [hh.tsum_eq]
  exact (summable_of_hasFiniteSupport hf).hasSum

end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.Data.all_gain
#print axioms FC.Fibre.ATG.H.adjust_sum
#print axioms FC.Fibre.ATG.H.traceContact_sum
