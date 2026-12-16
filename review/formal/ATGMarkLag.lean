import ATGMarkOrbit
import ATGMarkBands

/-! Orbit contact is the full integral contact over prime powers. The finite truncation is exact for any profile supported in the indicated bands. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Real MeasureTheory Set FeeBridge

variable {q : ℝ} {N : ℕ} {f : ℝ → ℝ}

def lag (q : ℝ) (N : ℕ) (f : ℝ → ℝ) (z : ℝ) :=
  f z * ∑ k∈Finset.range (N+1),f (z/q^(k+1))

theorem below_one (ho : SupportedAt q N f) {z : ℝ} (hz : z<1) : f z=0 :=
  ho z (fun h => hz.not_ge h.1)

theorem lag_eq (hq : 1<q) (ho : SupportedAt q N f) {u : ℝ} (hu : u<q)
    {i : ℕ} (hi : i≤N) :
    lag q N f (q^i*u) = f (q^i*u)*∑ j∈Finset.range i,f (q^j*u) := by
  have hp := zero_lt_one.trans hq
  unfold lag
  congr 1
  rw [←Finset.sum_subset (Finset.range_mono (hi.trans (Nat.le_succ _))) (by
    intro k _ hk
    rw [Finset.mem_range,not_lt] at hk
    refine below_one ho ((div_lt_one (pow_pos hp _)).mpr ?_)
    exact (mul_lt_mul_of_pos_left hu (pow_pos hp _)).trans_le
      (by rw [←pow_succ];exact pow_le_pow_right₀ hq.le (by omega)))]
  rw [←Finset.sum_range_reflect (fun j => f (q^j*u)) i]
  apply Finset.sum_congr rfl
  intro k hk
  have hh := Finset.mem_range.mp hk
  congr 1
  rw [show i-1-k=i-(k+1) by omega,pow_sub₀ _ hp.ne' (by omega),div_eq_mul_inv]
  ring

theorem contact_band (hq : 1<q) (ho : SupportedAt q N f) {u : ℝ} (hu : u<q) :
    (orbitContact hq N).scalar (orbit q N f u) = log q*band q (N+1) (lag q N f) u := by
  rw [scalar_orbit,band,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lag_eq hq ho hu (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  ring

theorem lag_off (hq : 1<q) (ho : SupportedAt q N f)
    {k : ℕ} (hk : N≤k) (z : ℝ) : f z*f (z/q^(k+1))/z^2=0 := by
  by_cases h : z∈Ico (1:ℝ) (q^(N+1))
  · have hp := zero_lt_one.trans hq
    have hu : z/q^(k+1)<1 := (div_lt_one (pow_pos hp _)).mpr
      (h.2.trans_le (pow_le_pow_right₀ hq.le (by omega)))
    rw [below_one ho hu,mul_zero,zero_div]
  rw [ho z h,zero_mul,zero_div]

theorem lag_eval (hq : 1<q) (ho : SupportedAt q N f)
    (hi : ∀ t : ℝ,0<t → IntegrableOn (fun z => f z*f (z/t)/z^2)
      (Ioi (0:ℝ)) MeasureTheory.volume) :
    Evaluates (MeasureTheory.volume.restrict (Ico (1:ℝ) q))
      (fun u => (orbitContact hq N).scalar (orbit q N f u)/u^2)
      ((∑' k : ℕ,∫ z in Ioi (0:ℝ), f z*f (z/q^(k+1))/z^2)*log q) := by
  have hp := zero_lt_one.trans hq
  have hs : SupportedAt q N (lag q N f) :=
    fun z hz => by rw [lag,ho z hz,zero_mul]
  have hh (k : ℕ) (_ : k∈Finset.range (N+1)) := hi (q^(k+1)) (pow_pos hp _)
  have he : (fun z => lag q N f z/z^2) =
      fun z => ∑ k∈Finset.range (N+1),f z*f (z/q^(k+1))/z^2 := by
    funext z
    rw [lag,Finset.mul_sum,Finset.sum_div]
  have hi' : IntegrableOn (fun z => lag q N f z/z^2) (Ioi (0:ℝ)) MeasureTheory.volume := by
    rw [he]
    exact integrable_finsetSum _ hh
  have ha := band_eval hq hs hi'
  have hv : (fun u => (orbitContact hq N).scalar (orbit q N f u)/u^2)
       =ᵐ[MeasureTheory.volume.restrict (Ico (1:ℝ) q)]
       (fun u => log q*(band q (N+1) (lag q N f) u/u^2)) := by
    filter_upwards [ae_restrict_mem (s:=Ico (1:ℝ) q) measurableSet_Ico] with u hu
    rw [contact_band hq ho hu.2,mul_div_assoc]
  refine ⟨(ha.1.const_mul _).congr hv.symm,?_⟩
  rw [integral_congr_ae hv,integral_const_mul,ha.2,he,integral_finsetSum _ hh,
    tsum_eq_sum (s:=Finset.range (N+1)),mul_comm]
  intro k hk
  have hu : N≤k := by rw [Finset.mem_range] at hk;omega
  simp only [lag_off hq ho hu,integral_zero]

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.contact_band
#print axioms FC.Fibre.ATG.H.Power.lag_eval
