import PositiveGainPivots

/-! A single column with a fixed reading order at each base
frequency. The integrability and rational pivot inequalities
are explicit inputs, independent of the final weight. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Positive
open Gain Real Set MeasureTheory intervalIntegral

structure Column (P : Profile) (p : ℝ) where
  read : ℝ → ℕ → ℕ → ℝ → ℝ
  cont : ∀ u∈Ico 1 p, ∀ k≤2, ∀ j<Zero.orderAt P (p^k*u), Continuous (read u k j)

variable {P : Profile} {p u c d w x : ℝ} {k : ℕ}

def Column.layers (s : Column P p) (u : ℝ) (k : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range (Zero.orderAt P (p^k*u)), s.read u k j x

def Column.lower (s : Column P p) (c d : ℝ) :=
  ∀ u∈Ico 1 p, ∀ k≤2, 0<Zero.orderAt P (p^k*u) →
    ∀ x : ℚ, 0≤x → Lower (Zero.orderAt P (p^k*u)) c d (p^k*x)
      (s.read u k 0 x) (s.read u k 1 x)

def Column.original (s : Column P p) (C D : WithTop ℝ) :=
  ∀ u∈Ico 1 p, ∀ k≤2, 0<Zero.orderAt P (p^k*u) →
    ∀ x : ℚ, 0≤x → Actual (Zero.orderAt P (p^k*u)) C D (p^k*x)
      (s.read u k 0 x) (s.read u k 1 x)

theorem Column.original.lower {s : Column P p} {C D : WithTop ℝ}
    (h : s.original C D) (hc : ↑c≤C) (hd : ↑d≤D) : s.lower c d :=
  fun u hu k hk hn x hx => (h u hu k hk hn x hx).lower hc hd

theorem Column.lower.weaken {s : Column P p} {C D : ℝ}
    (h : s.lower C D) (hc : c≤C) (hd : d≤D) : s.lower c d :=
  fun u hu k hk hn x hx => (h u hu k hk hn x hx).weaken hc hd

variable {s : Column P p}

theorem Column.layers_cont (s : Column P p) (hu : u∈Ico 1 p) (hk : k≤2) :
    Continuous (s.layers u k) :=
  continuous_finsetSum _ fun j hj => s.cont u hu k hk j (Finset.mem_range.mp hj)

theorem Column.lower.rational (h : s.lower c d) (hs : Sorted P)
    (hu : u∈Ico 1 p) (hk : k≤2) (x : ℚ) (hx : 0≤x) :
    branch (Zero.orderAt P (p^k*u)) c d (p^k*x) ≤ s.layers u k x := by
  have hh := layers_le_two hs (p^k*u)
  rcases (show Zero.orderAt P (p^k*u)=0 ∨ Zero.orderAt P (p^k*u)=1 ∨
      Zero.orderAt P (p^k*u)=2 by omega) with hz|hz|hz
  · simp [layers,hz,branch]
  · have h₁ := h u hu k hk (by omega) x hx
    rw [hz] at h₁
    simpa [layers,hz] using one_pivot h₁
  · have h₂ := h u hu k hk (by omega) x hx
    rw [hz] at h₂
    simpa [layers,hz,Finset.sum_range_succ] using two_pivots h₂

theorem Column.lower.real (h : s.lower c d) (hs : Sorted P)
    (hu : u∈Ico 1 p) (hk : k≤2) (hx : 0≤x) :
    branch (Zero.orderAt P (p^k*u)) c d (p^k*x) ≤ s.layers u k x :=
  extend hx (continuous_branch _ _ _ _) (s.layers_cont hu hk) (h.rational hs hu hk)

theorem Column.lower.isolated (h : s.lower c d) (hs : Sorted P)
    (hu : u∈Ico 1 p) (hk : k≤2) (hw : 0≤w) :
    iso P c d w (p^k*u) ≤ s.layers u k (w*u) := by
  rw [iso,show w*(p^k*u)=p^k*(w*u) by ring]
  exact h.real hs hu hk (mul_nonneg hw (zero_le_one.trans hu.1))

/-- Layers are indexed by naturals. The integer slot index may be
negative, but then its order is always zero for the given support. -/
def Column.term (s : Column P p) (u x : ℝ) (k : ℤ) :=
  (∑ j ∈ Finset.range (Zero.orderAt P (p^k*u)), s.read u k.toNat j x) / p^k

def Column.value (s : Column P p) (w u : ℝ) := ∑' k : ℤ, s.term u (w*u) k
def Column.integrable (s : Column P p) (w : ℝ) :=
  IntervalIntegrable (fun u => s.value w u/u^2) volume 1 p
def Column.amount (s : Column P p) (w : ℝ) := ∫ u in (1:ℝ)..p, s.value w u/u^2

theorem Column.value_eq (s : Column P p) (hs : Supported P) (hp : 2≤p)
    (hu : u∈Ico 1 p) (w : ℝ) :
    s.value w u=s.layers u 0 (w*u)+s.layers u 1 (w*u)/p+s.layers u 2 (w*u)/p^2 := by
  unfold value
  rw [tsum_eq_sum (s:=({0,1,2} : Finset ℤ))]
  · norm_num [term,layers,add_assoc]
  intro k hk
  simp at hk
  simp [term,absent_slot hs hp hu (show k<0 ∨ 3≤k by omega)]

theorem Column.lower.pointwise (h : s.lower c d) (hs : Supported P) (hp : 2≤p)
    (hu : u∈Ico 1 p) (hw : 0≤w) : base P p c d w u ≤ s.value w u := by
  have hp0 : 0≤p := by linarith
  have h₀ := h.isolated hs.sorted hu (by decide : 0≤(2:ℕ)) hw
  have h₁ := h.isolated hs.sorted hu (by decide : 1≤(2:ℕ)) hw
  have h₂ := h.isolated hs.sorted hu (by decide : 2≤(2:ℕ)) hw
  simp only [pow_zero,one_mul,pow_one] at h₀ h₁
  rw [base,s.value_eq hs hp hu]
  exact add_le_add (add_le_add h₀ (div_le_div_of_nonneg_right h₁ hp0))
    (div_le_div_of_nonneg_right h₂ (sq_nonneg p))

theorem Column.lower.integral (h : s.lower c d) (hs : Supported P) (hp : 2≤p)
    (hw : 0≤w) (hi : s.integrable w) : area P c d w ≤ s.amount w := by
  have hv := slots_area hs hp c d w
  rw [← hv.2,amount]
  apply intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) hv.1 hi
  intro u hu
  exact div_le_div_of_nonneg_right (h.pointwise hs hp ⟨hu.1.le,hu.2⟩ hw) (sq_nonneg u)

end FC.Positive
#print axioms FC.Positive.Column.original.lower
#print axioms FC.Positive.Column.value_eq
#print axioms FC.Positive.Column.lower.integral
