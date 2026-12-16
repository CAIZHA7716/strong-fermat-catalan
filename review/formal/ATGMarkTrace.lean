import ATGMarkE
import Mathlib.Algebra.Order.Floor.Semifield

/-! A single explicit family suffices for the trace term of H.
Its order is the sum of the five unshifted carries U=i/6, V=1/6.
We need only an upper estimate on this family's scalar energy. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.ATG.H.Trace
open Jet FeeBridge Real MeasureTheory Set Filter Topology

def digits (m : ℕ) := m%6
def t (N : ℕ) (z : ℝ) : ℕ := if ⌊z⌋₊≤N then digits ⌊z⌋₊ else 0

def carry (z : ℝ) (d : ℕ) : ℤ :=
   (⌊(d+1:ℝ)*z/6⌋₊:ℤ) - ⌊(d:ℝ)*z/6⌋₊ - ⌊z/6⌋₊

theorem carries (N : ℕ) (z : ℝ) :
    (t N z:ℤ) = if z<(N:ℝ)+1 then
      carry z 1+carry z 2+carry z 3+carry z 4+carry z 5 else 0 := by
  have he : ⌊z⌋₊≤N ↔ z<(N:ℝ)+1 := by
    rw [←Nat.lt_succ_iff,Nat.floor_lt' (by omega),Nat.cast_succ]
  have hm := Nat.floor_div_natCast z 6
  norm_num at hm
  simp only [t,he,digits,carry]
  split
  · norm_num [show (6:ℝ)*z/6=z by ring]
    omega
  · simp

theorem majorizes {P : Gain.Profile} (hs : Positive.Supported P)
    {N : ℕ} (hN : 4≤N) (z : ℝ) : Zero.orderAt P z≤2*t N z := by
  by_cases h : z∈Ico (1:ℝ) 5
  · have h₁ : 1≤⌊z⌋₊ := (Nat.le_floor (by simpa using h.1))
    have h₂ : ⌊z⌋₊<5 := (Nat.floor_lt' (by decide : 5≠0)).mpr (by simpa using h.2)
    have hp := Positive.layers_le_two hs.sorted z
    rw [t,ite_eq_left (show ⌊z⌋₊≤N by omega),digits]
    omega
  rw [Positive.outside hs (show z<1 ∨ 5≤z by
    simp only [mem_Ico,not_and_or,not_le,not_lt] at h;exact h)]
  exact Nat.zero_le _

def cell (m : ℕ) : Fees.Interval := (((m:ℝ)+1)⁻¹,(m:ℝ)⁻¹,(digits m:ℝ))
def pieces : ℕ → List Fees.Interval
  | 0 => []
  | N+1 => cell (N+1)::pieces N

theorem at_cell {m : ℕ} (hm : 0<m) (z : ℝ) :
    oneAt (cell m) z = if ⌊z⌋₊=m then (digits m:ℝ) else 0 := by
  have he : ⌊z⌋₊=m ↔ (m:ℝ)≤z ∧ z<(m:ℝ)+1 := by
    by_cases h : 0≤z
    · exact Nat.floor_eq_iff h
    rw [Nat.floor_of_nonpos (le_of_not_ge h)]
    have h' : z<(m:ℝ) := (lt_of_not_ge h).trans_le (by positivity)
    simp [h'.not_ge,Ne.symm hm.ne']
  simp only [oneAt,window,cell,inv_inv,indicator,mem_Ico,he]

theorem at_pieces (N : ℕ) (z : ℝ) : orderAt (pieces N) z=(t N z:ℝ) := by
  induction N with
  | zero =>
    by_cases hz : ⌊z⌋₊=0
    · simp [pieces,orderAt,t,hz,digits]
    simp [pieces,orderAt,t,hz]
  | succ N ih =>
    change oneAt (cell (N+1)) z+orderAt (pieces N) z=_
    rw [at_cell (by omega),ih,t,t]
    split_ifs <;> simp_all only [Nat.cast_zero,zero_add,add_zero] <;> omega

def B (N : ℕ) := ∫ z in Ioi (0:ℝ), (t N z:ℝ)/z
def A (N : ℕ) := CP (pieces N)-upper (pieces N)
def W (N : ℕ) := A N+B N*R (pieces N)-charges (pieces N)

/-- Consequence of the unshifted case of the null-profile estimate
in H, applied to this fixed sum of five carries. -/
def NullEstimate : Prop :=
  ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, |W N| ≤ C*((1+log ((N:ℝ)+1))^3/((N:ℝ)+1))

def Small := ∀ ε : ℝ,0<ε → ∃ N : ℕ, 4≤N ∧ |W N|<ε/6

theorem rate :
    Tendsto (fun N : ℕ => (1+log ((N:ℝ)+1))^3/((N:ℝ)+1)) atTop (𝓝 0) := by
  have hl : Tendsto (fun x : ℝ => (1+log x)^3/x) atTop (𝓝 0) := by
    have h (n : ℕ) : Tendsto (fun x : ℝ => log x ^ n / x) atTop (𝓝 0) := by
      simpa only [one_mul,add_zero] using tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
    have hh := (((h 0).add ((h 1).const_mul 3)).add ((h 2).const_mul 3)).add (h 3)
    simp only [mul_zero,add_zero] at hh
    refine hh.congr' ?_
    filter_upwards with x
    ring
  exact hl.comp (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem NullEstimate.limit (h : NullEstimate) : Tendsto W atTop (𝓝 0) := by
  obtain ⟨C,hc⟩ := h
  have hl := rate.const_mul C
  rw [mul_zero] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) (by
    simpa only [Real.norm_eq_abs] using hc) hl

theorem NullEstimate.small (h : NullEstimate) {ε : ℝ} (hε : 0<ε) :
    ∃ N : ℕ, 4≤N ∧ |W N|<ε/6 := by
  have hh := (h.limit.abs.eventually (gt_mem_nhds
    (show |(0:ℝ)|<ε/6 by rw [abs_zero];positivity)))
  exact ((eventually_ge_atTop 4).and hh).exists

end FC.Fibre.ATG.H.Trace
#print axioms FC.Fibre.ATG.H.Trace.carries
#print axioms FC.Fibre.ATG.H.Trace.at_pieces
#print axioms FC.Fibre.ATG.H.Trace.majorizes
#print axioms FC.Fibre.ATG.H.Trace.NullEstimate.small
