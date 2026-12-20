import Model
import CubicRate

namespace SFC3.Scaled
open Normal
noncomputable section

structure Form (d : ℝ) (G : Cubic ℤ) (P : BasisMap ℝ) : Prop where
  ne : d ≠ 0
  model : G.real = (standard d).change P
  det : |P.det| = t d

def δ (d : ℝ) := t d ^ 3
def L (d : ℝ) (P : BasisMap ℝ) : BasisMap ℝ :=
  ⟨t d*P.p,t d*P.q,t d*P.u,t d*P.v⟩
def Q (d : ℝ) (P : BasisMap ℝ) (x y : ℝ) :=
  (L d P).fst x y ^ 2 + (L d P).snd x y ^ 2

def phi (h q : ℝ) := (q-h)*(2*q+h)^2

variable {d : ℝ} {G : Cubic ℤ} {P : BasisMap ℝ}

theorem sign (d : ℝ) : s d = 1 ∨ s d = -1 := by unfold s; split <;> simp

theorem delta_sq (d : ℝ) : δ d ^ 2 = |d| := by
  rw [δ,← pow_mul]
  exact t_six d

theorem delta_pos (hd : d ≠ 0) : 0 < δ d := pow_pos (t_pos hd) _

theorem Form.abs_det (h : Form d G P) : |(L d P).det| = δ d := by
  have he : (L d P).det = t d ^ 2 * P.det := by unfold L BasisMap.det; ring
  rw [he,abs_mul,h.det,abs_of_nonneg (sq_nonneg _),δ]
  ring

theorem Form.cubic (h : Form d G P) (x y : ℝ) :
    ShortBasis.F (s d) ((L d P).fst x y) ((L d P).snd x y) = δ d * G.real.eval x y := by
  rw [h.model,Cubic.eval_change,standard_eval]
  simp only [ShortBasis.F,L,BasisMap.fst,BasisMap.snd,δ]
  ring

theorem Form.hessian (h : Form d G P) (x y : ℝ) :
    G.real.H x y = Bands.H (s d) ((L d P).fst x y) ((L d P).snd x y) := by
  have he : P.det^2 = t d^2 := by rw [← h.det,sq_abs]
  rw [h.model,Cubic.H_change,he]
  have hw : (standard d).W = 1 := by simp [Cubic.W,standard,s_sq]
  simp only [Cubic.H,hw,quad,Bands.H]
  simp only [Cubic.U,Cubic.V,standard,L,BasisMap.fst,BasisMap.snd]
  ring

theorem Form.negative (h : Form d G P) (hd : d < 0) (x y : ℝ) :
    Q d P x y = G.real.H x y := by
  rw [h.hessian,s,ite_eq_right (not_lt_of_ge hd.le)]
  unfold Q Bands.H
  ring

theorem Form.abs_H (h : Form d G P) (x y : ℝ) :
    |G.real.H x y| ≤ Q d P x y := by
  rw [h.hessian,abs_le]
  unfold Q Bands.H
  rcases sign d with he|he <;> rw [he] <;> constructor <;>
    linarith only [sq_nonneg ((L d P).fst x y),sq_nonneg ((L d P).snd x y)]

theorem Form.positive (h : Form d G P) (hd : 0 < d) (x y : ℝ) :
    phi (G.real.H x y) (Q d P x y) = 2*|d| * (G.real.eval x y)^2 := by
  have he : ∀ X Y : ℝ, phi (Bands.H 1 X Y) (X^2+Y^2) = 2*(ShortBasis.F 1 X Y)^2 := by
    intro X Y
    unfold Bands.H ShortBasis.F phi
    ring
  have hs : s d = 1 := by simp [s,hd]
  rw [h.hessian,hs,Q,he,← hs,h.cubic,mul_pow,delta_sq]
  ring

theorem phi_mono (h : ℝ) : StrictMonoOn (phi h) (Set.Ici |h|) := by
  intro a ha b _ hab
  change |h| ≤ a at ha
  have h0 := (abs_nonneg h).trans ha
  have hb := h0.trans_lt hab
  have h2 := pow_le_pow_left₀ (abs_nonneg h) ha 2
  rw [sq_abs] at h2
  have hm : 0 < 4*b^2 + 4*a*b + 4*a^2 - 3*h^2 := by
    linarith only [pow_pos hb 2,mul_nonneg h0 hb.le,h2,sq_nonneg a]
  unfold phi
  linarith only [mul_pos (sub_pos.mpr hab) hm]

theorem cast_eval (G : Cubic ℤ) (x y : ℤ) :
    G.real.eval x y = (G.eval x y : ℝ) := by simp [Cubic.eval,Cubic.real]

theorem cast_H (G : Cubic ℤ) (x y : ℤ) :
    G.real.H x y = (G.H x y : ℝ) := by
  simp [Cubic.H,quad,Cubic.U,Cubic.V,Cubic.W,Cubic.real]

end
end SFC3.Scaled
