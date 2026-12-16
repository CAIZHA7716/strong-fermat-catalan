import FlagJet
import JetModel

/-! Finite heights in the unscaled Eisenstein coordinates.
The correction is the actual difference of the two local row
minima, not an independent input. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Jet
open Fibre

def bottom {K : Type} [Field K] (v : Val K) (z w x : K) :=
  (min (v (1-x)) (v (z-w*x))).untop₀
def extra {K : Type} [Field K] (v : Val K) (z w x : K) :=
  bottom v z w x - min 0 (Gauss.ord v x)

variable {K : Type} [Field K] {v : Val K} {z w x : K}
    {a b d : ℝ} {q : ℕ}

theorem Eqv.ord (h : Eqv v x a) : Gauss.ord v x=a :=
  Eqv.unique (show Eqv v x (Gauss.ord v x) from Gauss.finite v h.ne) h

theorem bottom_eq (s : Scale v a b) (p : Eisen z w) (x : K) :
    min (v (1-x)) (v (z-w*x))=↑(bottom v z w x) := by
  have hn : min (v (1-x)) (v (z-w*x))≠⊤ := by
    intro h
    have h1 : v (1-x)=⊤ := top_unique (h ▸ min_le_left _ _)
    have h2 : v (z-w*x)=⊤ := top_unique (h ▸ min_le_right _ _)
    have hz : 1-x=0 := by
      by_contra hne
      exact WithTop.coe_ne_top ((Gauss.finite v hne).symm.trans h1)
    rw [← sub_eq_zero.mp hz,mul_one,show v (z-w)=↑(b/2) from p.rho s] at h2
    exact WithTop.coe_ne_top h2
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hn
  unfold bottom
  rw [← hr,WithTop.untop₀_coe]

theorem bottom_bound (s : Scale v a b) (p : Eisen z w)
    (hx : Ge v (1-x) d) (hd : d≤b/2) : d≤bottom v z w x := by
  have hh := (p.rho s).ge.down hd
  have hw := (cube_unit v p.right).ge
  have hu := hh.add ((hw.mul hx).down (by linarith))
  rw [show z-w+w*(1-x)=z-w*x by ring] at hu
  apply WithTop.coe_le_coe.mp
  rw [← bottom_eq s p]
  exact le_min hx hu

theorem extra_nonneg (s : Scale v a b) (p : Eisen z w) (x : K) :
    0≤extra v z w x := by
  unfold extra
  apply sub_nonneg.mpr
  apply bottom_bound s p
  · apply ((val_one v).ge.down (min_le_left _ _)).sub
    by_cases hx : x=0
    · rw [hx];exact Ge.zero _ _
    exact (show Eqv v x (Gauss.ord v x) from Gauss.finite v hx).ge.down (min_le_right _ _)
  · exact (min_le_left _ _).trans (by linarith only [s.hb])

theorem short_extra (s : Scale v 0 1) (hz : z^2+z+1=0)
    (hm : 2≤d) (hx : Eqv v (x^3-1) d) : 1/2≤extra v z (z^2) x := by
  have h : Eqv v (x^3-eps false) d := hx
  obtain ⟨ω,hw,hd,_⟩ := choose_root s hz (by linarith) h
  have hh := target_min s hz (Or.inr ⟨rfl,rfl⟩) hw
  have he : Ge v (1-ω) (1/2) := Eq.trans_le (Eq.symm hh) (min_le_left _ _)
  have h₁ := he.sub (hd.ge.down (by linarith))
  rw [show 1-ω-(x-ω)=1-x by ring] at h₁
  have h₂ := bottom_bound s (eisen hz) h₁ le_rfl
  unfold extra
  linarith only [h₂,min_le_left (0:ℝ) (Gauss.ord v x)]

variable [CharZero K]

theorem Eisen.canonical (p : Eisen z w) : z^2+z+1=0 ∧ w=z^2 := by
  have hz : z^2+z+1=0 := by
    apply mul_left_cancel₀ (by norm_num : (4:K)≠0)
    linear_combination p.det + (3*z-w+1)*p.sum
  exact ⟨hz,by linear_combination p.sum-hz⟩

end FC.Jet
#print axioms FC.Jet.bottom_eq
#print axioms FC.Jet.short_extra
