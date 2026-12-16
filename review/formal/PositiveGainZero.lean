import PositiveGainPairs

/-! Zero weight uses the same integer slots, integral and units as
the active tests. Only the two upper readings on the lower kernel
require additional data. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace FC.Positive
open Gain Real Set

variable {P : Profile} {p u c d δ : ℝ} {s : Column P p} {C D : WithTop ℝ}

def Column.controls (s : Column P p) (C D : WithTop ℝ) :=
  ∀ u∈Ico 1 p, Zero.orderAt P u=2 → 0<Zero.orderAt P (p*u) →
  ∀ δ, Approx D δ →
    (∀ c : ℝ, 0≤c → ↑c≤C → high p c δ ≤ s.read u 1 0 0) ∧
    (Zero.orderAt P (p*u)=2 → highNext p δ ≤ s.read u 1 1 0)

theorem Column.original.low (h : s.original C D) (hs : Supported P)
    (hu : u∈Ico 1 p) (hn : Zero.orderAt P u=2)
    (hc : ↑(0:ℝ)≤C) (hδ : Approx D δ) : min 0 δ ≤ s.layers u 0 0 := by
  have hd : ↑δ≤D := by
    rcases hδ with hδ|⟨hδ,_⟩
    · exact hδ.le
    · rw [hδ]; exact le_top
  have ht := (h.lower hc hd).real hs.sorted hu (by decide : 0≤(2:ℕ)) (le_refl (0:ℝ))
  simpa [hn,branch,min_left_comm,min_assoc,min_comm] using ht

theorem Column.upper_one (s : Column P p) (hn : Zero.orderAt P (p*u)=1) :
    s.layers u 1 0=s.read u 1 0 0 := by simp [layers,hn]

theorem Column.upper_two (s : Column P p) (hn : Zero.orderAt P (p*u)=2) :
    s.layers u 1 0=s.read u 1 0 0+s.read u 1 1 0 := by
  simp [layers,hn,Finset.sum_range_succ]

theorem Column.original.bounds (h : s.original C D) (hT : s.controls C D)
    (hp : 2≤p) (hs : Supported P) (hc : ↑c≤C) (hd : ↑d≤D) (hc0 : 0≤c)
    (hu : u∈Ico 1 p) :
    Zero.Bounds p c d (Zero.orderAt P u) (Zero.orderAt P (p*u))
      (Zero.orderAt P (p^2*u)) (s.value 0 u) := by
  have hl := h.lower hc hd
  have hc' : ↑(0:ℝ)≤C := (WithTop.coe_le_coe.mpr hc0).trans hc
  have h₃ : Zero.isolated c d (Zero.orderAt P (p^2*u))/p^2 ≤ s.layers u 2 0/p^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg p)
    simpa [Zero.isolated,I₂,I₁,iso,branch] using
      hl.isolated hs.sorted hu (by decide : 2≤(2:ℕ)) (le_refl (0:ℝ))
  obtain ⟨δ,hδ,hle⟩ := Approx.exists_ge hd
  constructor
  · simpa [Zero.isolated,I₂,I₁,base,iso,branch] using hl.pointwise hs hp hu (le_refl (0:ℝ))
  · intro hi hj
    have hv := hT u hu hi (by omega) δ hδ
    rw [s.value_eq hs hp hu,zero_mul,s.upper_one hj]
    apply add_le_add _ h₃
    exact (pair_first hp hle (hv.1 c hc0 hc)).trans
      (add_le_add_left (h.low hs hu hi hc' hδ) _)
  · intro hi hj _
    have hv := hT u hu hi (by omega) δ hδ
    rw [s.value_eq hs hp hu,zero_mul,s.upper_two hj]
    apply add_le_add _ h₃
    exact (pair_second hp hle (hv.1 0 le_rfl hc') (hv.2 hj)).trans
      (add_le_add_left (h.low hs hu hi hc' hδ) _)

end FC.Positive

namespace FC.Zero
open Gain FC.Positive
variable {K E : Type} [Field K] [Field E] {v : Jet.Val K} {j : Jet.Lift v E}

def Reading (j : Jet.Lift v E) (y : K) (P : Profile) (p g : ℝ) : Prop :=
  ∃ s : Column P p, s.original (v y) (j.w (j.φ y*j.L y)) ∧ s.uniform ∧
    s.controls (v y) (j.w (j.φ y*j.L y)) ∧ s.amount 0/(mass P:ℝ) ≤ g

variable {P : Profile} {p c d g e h δ : ℝ} {y : K}

theorem Reading.valid (f : Reading j y P p g) (hp : 2≤p) (hs : Supported P)
    (hc : Jet.Ge v y c) (hd : Jet.Diff j y d) (hc0 : 0≤c) (hdc : d≤c) :
    Valid P p c d g := by
  obtain ⟨s,h,hu,ht,hg⟩ := f
  let t : Spectrum P p c d :=
    ⟨s.value 0,hu.integrable hs hp le_rfl,
      fun _ hu hv => h.bounds ht hp hs hc hd hc0 ⟨hu,hv⟩⟩
  exact ⟨hc0,hdc,hs.mass_pos,t,hg⟩

theorem Reading.neutral {q : ℕ} (f : Reading j y P q g) (hq : Nat.Prime q)
    (hs : Supported P) (hc : Jet.Ge v y 0) (hd : Jet.Diff j y (-h)) (hh : 0≤h)
    (he : δ≤e) : Fibre.Test.neutral P q h δ g e :=
  ⟨hh,he,f.valid (by exact_mod_cast hq.two_le) hs hc hd le_rfl (neg_nonpos.mpr hh)⟩

theorem raw_reading {q : ℕ} (hq : Nat.Prime q) {raw : ℕ → ℕ → ℝ} {i : ℕ}
    {s : Column P q} (ho : s.original (v y) (j.w (j.φ y*j.L y)))
    (hu : s.uniform) (ht : s.controls (v y) (j.w (j.φ y*j.L y)))
    (hr : raw q i = s.amount 0*lg q) :
    Reading j y P q (FeeBridge.perUnit P raw q i) := by
  have h0 : raw q i=(s.amount 0-0*0)*lg q := by simp [hr]
  have h1 := perUnit_eq hq h0
  exact ⟨s,ho,hu,ht,by simpa only [mul_zero,sub_zero] using h1.ge⟩

end FC.Zero
#print axioms FC.Positive.Column.original.bounds
#print axioms FC.Zero.Reading.valid
#print axioms FC.Zero.raw_reading
