import ATGMarkLag
import ATGMarkSixArch
import ATGMarkGrid

/-! The two scalar contact integrals appearing in the symmetric block are genuine orbits for every N≥4. No upper restriction on the number of trace slots is imposed. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet FeeBridge MeasureTheory Set

variable {q N : ℕ} {P : Gain.Profile}

theorem prime (hq : q.Prime) : (1:ℝ)<q := by exact_mod_cast hq.one_lt

theorem band_bound (hq : q.Prime) (N : ℕ) :
    (N:ℝ)+1 ≤ (q:ℝ)^(N+1) := by
  exact_mod_cast (Nat.lt_two_pow_self (n:=N+1)).le.trans (Nat.pow_le_pow_left hq.two_le _)

theorem mark_support (hs : Positive.Supported P) (hq : q.Prime) (hN : 4≤N) :
    SupportedAt q N (fun z => (Zero.orderAt P z:ℝ)) := by
  intro z hz
  have h : (5:ℝ)≤(N:ℝ)+1 := by exact_mod_cast show 5≤N+1 by omega
  dsimp only
  rw [Positive.outside hs (show z<1 ∨ 5≤z by
    by_cases hh : z<1
    · exact .inl hh
    exact .inr (h.trans ((band_bound hq N).trans (le_of_not_gt fun h' => hz ⟨not_lt.mp hh,h'⟩)))),
    Nat.cast_zero]

theorem trace_support (hq : q.Prime) (N : ℕ) :
    SupportedAt q N (fun z => (Trace.t N z:ℝ)) :=
  fun z hz => Grid.trace_out N z (fun h => hz ⟨h.1,h.2.trans_le (band_bound hq N)⟩)

theorem long_pair {I J : Fees.Interval} (h : Six.Box.Ordered I) (r : ℝ) :
    Evaluates (MeasureTheory.volume.restrict (Ioi (0:ℝ))) (pairScalar I J r) (scalar I J r) := by
  have he : pairScalar I J r=(overlap I J r).indicator (fun z => I.2.2*J.2.2/z^2) := by
    funext z
    by_cases hu : z ∈ window I <;> by_cases hv : z/r ∈ window J <;>
      simp [pairScalar,oneAt,indicator,overlap,hu,hv]
  have hm : MeasurableSet (overlap I J r) :=
    measurableSet_Ico.inter (measurableSet_Ico.preimage
      (measurable_id.div_const r : Measurable (fun z : ℝ => z/r)))
  have hi : IntegrableOn (fun z => I.2.2*J.2.2/z^2) (overlap I J r) MeasureTheory.volume :=
    (cut_integrable (inv_pos.mpr h.right) I.1⁻¹ _).mono_set (fun _ hz => hz.1)
  have hs : overlap I J r ⊆ Ioi (0:ℝ) := fun z hz =>
    (inv_pos.mpr h.right).trans_le hz.1.1
  rw [he]
  refine ⟨(hi.integrable_indicator hm).integrableOn, ?_⟩
  rw [setIntegral_indicator hm,inter_eq_self_of_subset_right hs]
  rfl

theorem long_integral (N : ℕ) (r : ℝ) :
    IntegrableOn (fun z => (Trace.t N z:ℝ)*Trace.t N (z/r)/z^2)
      (Ioi (0:ℝ)) MeasureTheory.volume := by
  have h := pair_integral (fun I J => pairScalar I J r) (fun I J => scalar I J r)
    (L:=Trace.pieces N) (fun I hi J _ => long_pair ((Six.cell_prop N).1 I hi).1 r)
  simpa only [IntegrableOn,pairScalar,div_eq_mul_inv,←order_mul,Trace.at_pieces] using h.1

theorem trace_eval (hq : q.Prime) (N : ℕ) :
    Evaluates (MeasureTheory.volume.restrict (Ico (1:ℝ) q))
      (fun u => (orbitContact (prime hq) N).scalar
        (orbit q N (fun z => (Trace.t N z:ℝ)) u)/u^2)
      (oneCharge (Trace.pieces N) q) := by
  have h := lag_eval (prime hq) (trace_support hq N) (fun r _ => long_integral N r)
  simpa only [oneCharge,Hcontact,Trace.at_pieces,Nat.cast_pow,lg] using h

theorem mark_eval (hs : Positive.Supported P) (hq : q.Prime) (hN : 4≤N) :
    Evaluates (MeasureTheory.volume.restrict (Ico (1:ℝ) q))
      (fun u => (orbitContact (prime hq) N).scalar
        (orbit q N (fun z => (Zero.orderAt P z:ℝ)) u)/u^2)
      (C₀ P q) := by
  have hi (t : ℝ) (ht : 0<t) := contact_integrable hs ht
  simp_rw [order_eq] at hi
  have hh := lag_eval (prime hq) (mark_support hs hq hN) hi
  rw [C₀,mul_comm]
  exact hh

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.trace_eval
#print axioms FC.Fibre.ATG.H.Power.mark_eval
