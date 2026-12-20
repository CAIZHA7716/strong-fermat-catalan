import Denominator
import FromRepresentative

namespace SFC3.Complete
open Scaled

def Strict (G : Cubic ℤ) (T : BasisMap ℤ) (d k n : ℤ) : Prop :=
  let h := k*G.H T.p T.u
  |h| < n ∧ (d < 0 ∨ 2*d*(G.eval T.p T.u)^2*k^3 < (n-h)*(2*n+h)^2)

def weight (d g B w : ℤ) := 121*w^4*(B-1)+(if 0 < d then 50*g^2 else 0)

/-- Exactly the two alternatives at the first omitted denominator. -/
def Cut (G : Cubic ℤ) (T : BasisMap ℤ) (d M g B w : ℤ) : Prop :=
  100*B^2 ≤ 49*(|d| * M^2)*w^4 ∨
  Strict G T d (weight d g B w) (121*w^4*w^2*(|d| * M^2))

structure Bounds (G : Cubic ℤ) (T : BasisMap ℤ) (d M g K B Y : ℤ) : Prop where
  pos : 0 < B
  end_nonneg : 0 ≤ Y
  large : 25*g^4 ≤ |d| * M^2
  scale : 2 ≤ K
  rate : 25*(K*g)^4 ≤ 16*(|d| * M^2)
  short : TestZ d (G.eval T.p T.u) (G.H T.p T.u) (25*(|d| * M^2))
  cut : Cut G T d M g B (Y+1)

variable {G : Cubic ℤ} {T : BasisMap ℤ} {P : BasisMap ℝ}
  {d M g K B Y w m b x y : ℤ}

theorem Cut.real (c : Cut G T d M g B w) (hb : 0 < B) (f : Form d G P) :
    100*(B:ℝ)^2 ≤ 49*(|(d:ℝ)| * (M:ℝ)^2)*(w:ℝ)^4 ∨
      Q d P T.p T.u*(121*(w:ℝ)^4*((B:ℝ)-1)+(if 0 < (d:ℝ) then 50*(g:ℝ)^2 else 0)) <
        121*(w:ℝ)^4*(w:ℝ)^2*(|(d:ℝ)| * (M:ℝ)^2) := by
  rcases c with h|h
  · left; exact_mod_cast h
  · right
    have hk : 0 ≤ weight d g B w := by
      have hb' : 0 ≤ B-1 := by omega
      unfold weight
      split <;> positivity
    have ht := (f.strict_upper_int T.p T.u hk).mpr h
    rw [mul_comm] at ht
    unfold weight at ht
    push_cast at ht
    simpa only [Int.cast_pos] using ht

theorem Bounds.truncate (h : Bounds G T d M g K B Y) (f : Form d G P)
    (grid : Grid d P T M m g) (hy : 1 ≤ y)
    (hf : |G.eval (T.fst x y) (T.snd x y)| = m)
    (hh : G.H (T.fst x y) (T.snd x y) = -b) (hb : -b < B) : y ≤ Y := by
  obtain ⟨he,hb'⟩ := target_int (T := T) (x := x) (y := y) hf hh
  have hy' : (1:ℝ) ≤ y := by exact_mod_cast hy
  have hu : -(b:ℝ) ≤ (B:ℝ)-1 := by exact_mod_cast (show -b ≤ B-1 by omega)
  have hw : (0:ℝ) ≤ ((Y+1:ℤ):ℝ) := by exact_mod_cast (by have := h.end_nonneg; omega : 0 ≤ Y+1)
  have he' := f.denominator_cutoff grid hy' he hb' hu hw (h.cut.real h.pos f)
  have : y < Y+1 := by exact_mod_cast he'
  omega

end SFC3.Complete
