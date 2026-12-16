import PositiveGainBase

/-! The original base-frequency slots. The Jacobian of z=q*u gives
q⁻¹ for dR. Only the first three slots can be active on [1,5). -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FC.Positive
open Gain Real Set MeasureTheory intervalIntegral
variable {P : Profile} {p u : ℝ}

def lift (f : ℝ → ℝ) (q u : ℝ) := q * f (q*u)
def base (P : Profile) (p c d w u : ℝ) :=
  iso P c d w u+iso P c d w (p*u)/p+iso P c d w (p^2*u)/p^2

theorem split_point (P : Profile) (hp : 2≤p) (c d w : ℝ) :
    (fun u => base P p c d w u/u^2)=fun u =>
      density P c d w u + lift (density P c d w) p u + lift (density P c d w) (p^2) u := by
  funext u
  have hp0 : 0<p := by linarith
  unfold base lift density
  by_cases h : u=0
  · simp [h]
  field_simp

theorem cube (hp : 2≤p) : 5≤p^3 :=
  le_trans (by norm_num : (5:ℝ)≤2^3) (pow_le_pow_left₀ (by norm_num) hp 3)

theorem full (h : Supported P) (hp : 2≤p) (c d w : ℝ) :
    (∫ z in (1:ℝ)..p^3, density P c d w z)=area P c d w := by
  have hp3 := cube hp
  rw [integral_of_le (by linarith : (1:ℝ)≤p^3),integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo,setIntegral_eq_integral_of_forall_compl_eq_zero,
    (area_all h.good h.sorted c d w).2]
  intro z hz
  have ho : z<1 ∨ 5≤z := by
    simp only [mem_Ico] at hz
    by_cases hh : z<1
    · exact Or.inl hh
    · exact Or.inr (hp3.trans (le_of_not_gt fun hy => hz ⟨le_of_not_gt hh,hy⟩))
  simp [density,iso,outside h ho,branch]

theorem lifted {f : ℝ → ℝ} {q p : ℝ} (hf : Integrable f volume) (hq : 0<q) :
    IntervalIntegrable (lift f q) volume 1 p ∧
    (∫ u in (1:ℝ)..p, lift f q u)=∫ z in q..q*p, f z := by
  have h := ((hf.intervalIntegrable (a:=q) (b:=q*p)).comp_mul_left (c:=q))
  rw [div_self hq.ne',mul_div_cancel_left₀ _ hq.ne'] at h
  refine ⟨h.const_mul q,?_⟩
  unfold lift
  rw [intervalIntegral.integral_const_mul,integral_comp_mul_left f hq.ne',
    mul_one,smul_eq_mul,mul_inv_cancel_left₀ hq.ne']

theorem slots_area (h : Supported P) (hp : 2≤p) (c d w : ℝ) :
    IntervalIntegrable (fun u => base P p c d w u/u^2) volume 1 p ∧
    (∫ u in (1:ℝ)..p, base P p c d w u/u^2)=area P c d w := by
  have hp0 : 0<p := by linarith
  have hi := (area_all h.good h.sorted c d w).1
  have h₀ := hi.intervalIntegrable (a:=1) (b:=p)
  have h₁ := lifted (p:=p) hi hp0
  have h₂ := lifted (p:=p) hi (pow_pos hp0 2)
  rw [split_point P hp c d w]
  refine ⟨(h₀.add h₁.1).add h₂.1,?_⟩
  rw [intervalIntegral.integral_add (h₀.add h₁.1) h₂.1,
    intervalIntegral.integral_add h₀ h₁.1,h₁.2,h₂.2,
    ← pow_two,← pow_succ,integral_add_adjacent_intervals h₀ hi.intervalIntegrable,
    integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable,
    full h hp c d w]

theorem absent_slot (h : Supported P) (hp : 2≤p) (hu : u∈Ico 1 p)
    {k : ℤ} (hk : k<0 ∨ 3≤k) : Zero.orderAt P (p^k*u)=0 := by
  have hp1 : 1≤p := by linarith
  have hp0 : 0<p := by linarith
  have hu0 : 0<u := zero_lt_one.trans_le hu.1
  apply outside h
  rcases hk with hk|hk
  · left
    have hh := zpow_le_zpow_right₀ hp1 (by omega : k≤-1)
    rw [zpow_neg_one] at hh
    exact (mul_le_mul_of_nonneg_right hh hu0.le).trans_lt
      ((inv_mul_lt_iff₀ hp0).mpr (by simpa using hu.2))
  · right
    have hh := zpow_le_zpow_right₀ hp1 hk
    have hn : p^3 ≤ p^k := by simpa only [zpow_ofNat] using hh
    exact (cube hp).trans (hn.trans (le_mul_of_one_le_right (by positivity) hu.1))

/-- Recover the slot number by the floor formula, including u=1. -/
theorem slot_index (hp : 2≤p) (hu : u∈Ico 1 p) (k : ℕ) :
    ⌊log (p^k*u)/log p⌋₊=k := by
  have hp1 : 1<p := by linarith
  have hp0 : 0<p := zero_lt_one.trans hp1
  have hu0 : 0<u := zero_lt_one.trans_le hu.1
  have hl := log_pos hp1
  have hlu := log_nonneg hu.1
  have hlt := log_lt_log hu0 hu.2
  rw [log_mul (pow_pos hp0 k).ne' hu0.ne',log_pow]
  exact (Nat.floor_eq_iff (by positivity)).mpr
    ⟨(le_div_iff₀ hl).mpr (by linarith),(div_lt_iff₀ hl).mpr (by linarith)⟩

end FC.Positive
#print axioms FC.Positive.slots_area
#print axioms FC.Positive.absent_slot
#print axioms FC.Positive.slot_index
