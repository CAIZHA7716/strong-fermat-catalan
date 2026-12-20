import CubicRate
import Witness

namespace SFC3.Bands
open ShortBasis

variable {σ U V S T X Y D g K s r : ℝ} {x y : ℤ}

/-- The same root works for every witness that meets the band inequalities. -/
theorem root_and_witness (h : Data σ U V S T X Y (x:ℝ) (y:ℝ) D g)
    (hsign : σ = 1 ∨ σ = -1) (hk : 5*K^2*g^2 ≤ 4*D)
    (band : Interval K s r) (hs : s ≤ (y:ℝ)) (hr : (y:ℝ) ≤ r) :
    ∃ α : ℝ, F σ (U*α+S) (V*α+T) = 0 ∧
      2*K*(y:ℝ)^3*|(x:ℝ)/y-α| < 1 ∧
      ∀ a b : ℤ, Witness α r a b →
        b*x = a*y ∧ (Int.gcd x y = 1 → Int.gcd a b = 1 → x = a ∧ y = b) := by
  obtain ⟨α,hroot,hx⟩ := cubic_rate h hsign hk
  exact ⟨α,hroot,hx,fun _ _ hw =>
    ⟨cross_eq band hs hr hw hx,witness_eq band hs hr hw hx⟩⟩

/-- Entries may be shared by different roots. No root partner needs to be known
    for the input point, provided the finite table covers each real root. -/
def CoversRoots (σ U V S T r : ℝ) (L : Finset (ℤ × ℤ)) : Prop :=
  ∀ α : ℝ, F σ (U*α+S) (V*α+T) = 0 →
    ∃ z ∈ L, Witness α r z.1 z.2 ∧ Int.gcd z.1 z.2 = 1

theorem band_cover {L : Finset (ℤ × ℤ)}
    (h : Data σ U V S T X Y (x:ℝ) (y:ℝ) D g)
    (hsign : σ = 1 ∨ σ = -1) (hk : 5*K^2*g^2 ≤ 4*D)
    (band : Interval K s r) (hs : s ≤ (y:ℝ)) (hr : (y:ℝ) ≤ r)
    (hc : Int.gcd x y = 1) (cover : CoversRoots σ U V S T r L) :
    (x,y) ∈ L ∧ 7*y^2*(D:ℝ) < 10*H σ X Y := by
  obtain ⟨α,hroot,_,hw⟩ := root_and_witness h hsign hk band hs hr
  obtain ⟨⟨a,b⟩,mem,hz,hp⟩ := cover α hroot
  obtain ⟨ex,ey⟩ := (hw a b hz).2 hc hp
  exact ⟨by rw [ex,ey]; exact mem,(hessian_bounds h hsign).2⟩

end SFC3.Bands
