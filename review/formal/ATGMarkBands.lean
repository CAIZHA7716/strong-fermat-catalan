import ATGMarkIntegral

/-! Pass from all reciprocal frequencies to one base interval by adding finitely many discounted orbits. The endpoint convention is [1,q). -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open MeasureTheory Set FeeBridge

variable {q : ℝ} {N : ℕ} {f : ℝ → ℝ}

def band (q : ℝ) (m : ℕ) (f : ℝ → ℝ) (u : ℝ) :=
  ∑ i∈Finset.range m, f (q^i*u)/q^i

theorem band_step (hq : 1<q) {f : ℝ → ℝ} (hf : Integrable f MeasureTheory.volume) (m : ℕ) :
    IntervalIntegrable (fun u => ∑ i∈Finset.range m,Positive.lift f (q^i) u)
      MeasureTheory.volume 1 q ∧
    (∫ u in (1:ℝ)..q, ∑ i∈Finset.range m,Positive.lift f (q^i) u)=
      ∫ z in (1:ℝ)..q^m,f z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Positive.lifted (p:=q) hf (pow_pos (zero_lt_one.trans hq) m)
    simp only [Finset.sum_range_succ]
    refine ⟨ih.1.add h.1,?_⟩
    rw [intervalIntegral.integral_add ih.1 h.1,ih.2,h.2,
      intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable,
      pow_succ]

def SupportedAt (q : ℝ) (N : ℕ) (f : ℝ → ℝ) := ∀ z∉Ico (1:ℝ) (q^(N+1)),f z=0

theorem band_eval (hq : 1<q) (ho : SupportedAt q N f)
    (hf : IntegrableOn (fun z => f z/z^2) (Ioi (0:ℝ)) MeasureTheory.volume) :
    Evaluates (MeasureTheory.volume.restrict (Ico (1:ℝ) q))
      (fun u => band q (N+1) f u/u^2) (∫ z in Ioi (0:ℝ), f z/z^2) := by
  let g := fun z => f z/z^2
  have h₀ (z : ℝ) (hz : z∉Ioi (0:ℝ)) : g z=0 := by
    rw [show g z = f z/z^2 from rfl,ho z (fun h => hz (zero_lt_one.trans_le h.1)),zero_div]
  have hi : Integrable g MeasureTheory.volume := by
    have he : (Ioi (0:ℝ)).indicator g=g := by
      funext z
      by_cases h : z∈Ioi (0:ℝ)
      · exact indicator_of_mem h _
      rw [indicator_of_notMem h,(h₀ z h)]
    rw [←he]
    exact hf.integrable_indicator measurableSet_Ioi
  have he : (fun u => band q (N+1) f u/u^2) =
      fun u => ∑ i∈Finset.range (N+1), Positive.lift g (q^i) u := by
    funext u
    rw [band,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold Positive.lift g
    have hp := pow_pos (zero_lt_one.trans hq) i
    by_cases hu : u=0
    · simp [hu]
    field_simp
  have h := band_step hq hi (N+1)
  rw [he]
  refine ⟨?_,?_⟩
  · rw [←show MeasureTheory.volume.restrict (Ioc (1:ℝ) q)=
          MeasureTheory.volume.restrict (Ico (1:ℝ) q) from
         Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hq.le).mp h.1
  rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le hq.le,h.2,
    intervalIntegral.integral_of_le (one_le_pow₀ hq.le),←integral_Ico_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => show g z=0 by
      rw [show g z = f z/z^2 from rfl,ho z hz,zero_div])]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero h₀).symm

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.band_eval
