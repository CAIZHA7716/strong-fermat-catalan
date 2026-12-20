import Scaling
import BandCover

namespace SFC3.Scaled
open Normal
noncomputable section

def frame (d : ℝ) (P : BasisMap ℝ) (T : BasisMap ℤ) := (L d P).comp T.real
def area (d M : ℝ) := δ d * M

structure Grid (d : ℝ) (P : BasisMap ℝ) (T : BasisMap ℤ) (M m g : ℝ) : Prop where
  pos : 0 < M
  index : |(T.det:ℝ)| = M
  g_pos : 0 < g
  mul : g*M = m
  large : 5*g^2 ≤ area d M
  short : 4*Q d P T.p T.u ≤ 5*area d M

variable {d M m g x y b K : ℝ} {G : Cubic ℤ} {P : BasisMap ℝ} {T : BasisMap ℤ}

theorem area_sq (d M : ℝ) : area d M ^ 2 = |d| * M^2 := by
  rw [area,mul_pow,delta_sq]

theorem Form.frame_det (h : Form d G P) (hi : |(T.det:ℝ)| = M) :
    |(frame d P T).det| = area d M := by
  have ht : T.real.det = (T.det:ℝ) := by simp [BasisMap.det,BasisMap.real]
  rw [frame,BasisMap.det_comp,abs_mul,h.abs_det,ht,hi,area]

theorem Form.frame_eval (h : Form d G P) (T : BasisMap ℤ) (x y : ℝ) :
    let A := frame d P T
    ShortBasis.F (s d) (A.fst x y) (A.snd x y) =
      δ d * G.real.eval (T.real.fst x y) (T.real.snd x y) := by
  dsimp only [frame]
  rw [BasisMap.fst_comp,BasisMap.snd_comp,h.cubic]

theorem Form.frame_H (h : Form d G P) (T : BasisMap ℤ) (x y : ℝ) :
    let A := frame d P T
    G.real.H (T.real.fst x y) (T.real.snd x y) =
      Bands.H (s d) (A.fst x y) (A.snd x y) := by
  dsimp only [frame]
  rw [BasisMap.fst_comp,BasisMap.snd_comp,h.hessian]

theorem Form.root_iff (h : Form d G P) (T : BasisMap ℤ) (α : ℝ) :
    let A := frame d P T
    ShortBasis.F (s d) (A.p*α+A.q) (A.u*α+A.v) = 0 ↔
      G.real.eval (T.real.fst α 1) (T.real.snd α 1) = 0 := by
  have eq := h.frame_eval T α 1
  simp only [BasisMap.fst,BasisMap.snd,mul_one] at eq ⊢
  rw [eq,mul_eq_zero,or_iff_right (delta_pos h.ne).ne']

theorem Form.data (h : Form d G P) (w : Grid d P T M m g) (hy : 1 ≤ y)
    (hf : |G.real.eval (T.real.fst x y) (T.real.snd x y)| = m) :
    let A := frame d P T
    ShortBasis.Data (s d) A.p A.u A.q A.v (A.fst x y) (A.snd x y) x y (area d M) g := by
  let A := frame d P T
  refine ⟨?_,w.g_pos,w.large,w.short,hy,?_,?_,?_⟩
  · rw [mul_comm A.u A.q]
    exact h.frame_det w.index
  · unfold BasisMap.fst; ring
  · unfold BasisMap.snd; ring
  · rw [h.frame_eval T x y,abs_mul,abs_of_pos (delta_pos h.ne),hf,← w.mul,area]
    ring

/-- A root in the original lattice columns and the bound on the original Hessian. -/
theorem Form.approx (h : Form d G P) (w : Grid d P T M m g) (hy : 1 ≤ y)
    (hf : |G.real.eval (T.real.fst x y) (T.real.snd x y)| = m)
    (hh : G.real.H (T.real.fst x y) (T.real.snd x y) = -b)
    (hk : 5*K^2*g^2 ≤ 4*area d M) :
    (∃ α : ℝ, G.real.eval (T.real.fst α 1) (T.real.snd α 1) = 0 ∧
      2*K*y^3*|x/y-α| < 1) ∧ 7*y^2*area d M < 10*(-b) := by
  have data := h.data w hy hf
  obtain ⟨α,hr,hc⟩ := Bands.cubic_rate data (sign d) hk
  refine ⟨⟨α,(h.root_iff T α).mp hr,hc⟩,?_⟩
  rw [← hh,h.frame_H T x y]
  exact (Bands.hessian_bounds data (sign d)).2

theorem target_int {x y m b : ℤ}
    (hf : |G.eval (T.fst x y) (T.snd x y)| = m)
    (hh : G.H (T.fst x y) (T.snd x y) = -b) :
    |G.real.eval (T.real.fst x y) (T.real.snd x y)| = (m:ℝ) ∧
      G.real.H (T.real.fst x y) (T.real.snd x y) = -(b:ℝ) := by
  have hx : T.real.fst x y = (T.fst x y:ℝ) := by simp [BasisMap.fst,BasisMap.real]
  have hy : T.real.snd x y = (T.snd x y:ℝ) := by simp [BasisMap.snd,BasisMap.real]
  rw [hx,hy,cast_eval,cast_H]
  exact_mod_cast And.intro hf hh

theorem Form.approx_int {x y m b : ℤ} (h : Form d G P) (w : Grid d P T M m g)
    (hy : 1 ≤ y) (hf : |G.eval (T.fst x y) (T.snd x y)| = m)
    (hh : G.H (T.fst x y) (T.snd x y) = -b) (hk : 5*K^2*g^2 ≤ 4*area d M) :
    (∃ α : ℝ, G.real.eval (T.real.fst α 1) (T.real.snd α 1) = 0 ∧
      2*K*(y:ℝ)^3*|(x:ℝ)/y-α| < 1) ∧ 7*(y:ℝ)^2*area d M < 10*(-(b:ℝ)) := by
  obtain ⟨he,hb⟩ := target_int (T := T) (x := x) (y := y) hf hh
  exact h.approx w (by exact_mod_cast hy) he hb hk

theorem Form.cover {x y m b : ℤ} {lo hi : ℝ} {Z : Finset (ℤ × ℤ)}
    (h : Form d G P) (w : Grid d P T M m g)
    (hf : |G.eval (T.fst x y) (T.snd x y)| = m)
    (hh : G.H (T.fst x y) (T.snd x y) = -b) (hc : Int.gcd x y = 1)
    (hk : 5*K^2*g^2 ≤ 4*area d M) (band : Bands.Interval K lo hi)
    (hl : lo ≤ (y:ℝ)) (hu : (y:ℝ) ≤ hi)
    (cover : ∀ α : ℝ, G.real.eval (T.real.fst α 1) (T.real.snd α 1) = 0 →
      ∃ z ∈ Z, Bands.Witness α hi z.1 z.2 ∧ Int.gcd z.1 z.2 = 1) :
    (x,y) ∈ Z ∧ 7*(y:ℝ)^2*area d M < 10*(-(b:ℝ)) := by
  obtain ⟨he,hb⟩ := target_int (T := T) (x := x) (y := y) hf hh
  have data := h.data w (band.lower.trans hl) he
  rw [← hb,h.frame_H T x y]
  exact Bands.band_cover data (sign d) hk band hl hu hc
    (fun α ha => cover α ((h.root_iff T α).mp ha))

end
end SFC3.Scaled
