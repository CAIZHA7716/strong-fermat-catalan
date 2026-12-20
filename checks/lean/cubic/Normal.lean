import Descent
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Real normal form with an explicit change of coordinates. -/
namespace SFC3
noncomputable section

def BasisMap.equiv (M : BasisMap ℝ) (h : M.det ≠ 0) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (M.fst z.1 z.2, M.snd z.1 z.2)
  invFun z := ((M.v*z.1 - M.q*z.2)/M.det, (M.p*z.2 - M.u*z.1)/M.det)
  left_inv z := by
    apply Prod.ext <;> dsimp only [BasisMap.fst, BasisMap.snd] <;>
      field_simp <;> unfold BasisMap.det <;> ring
  right_inv z := by
    apply Prod.ext <;> dsimp only [BasisMap.fst, BasisMap.snd] <;>
      field_simp <;> unfold BasisMap.det <;> ring
  map_add' x y := by
    apply Prod.ext <;> simp [BasisMap.fst, BasisMap.snd] <;> ring
  map_smul' c x := by
    apply Prod.ext <;> simp [BasisMap.fst, BasisMap.snd] <;> ring

namespace Normal
variable {a b d m r ρ : ℝ}

theorem root_exists (a b : ℝ) : ∃ ρ : ℝ, ρ^3 + 3*b*ρ = 2*a := by
  let R := 1 + |2*a| + |3*b|
  have hR : 1 ≤ R := by unfold R; linarith [abs_nonneg (2*a), abs_nonneg (3*b)]
  have hs : |2*a| ≤ R^2 + 3*b := by
    have hr : 1+|2*a| ≤ R + 3*b := by unfold R; linarith [neg_le_abs (3*b)]
    nlinarith [sq_nonneg (R-1)]
  have hb : |2*a| ≤ R * (R^2+3*b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) ((abs_nonneg _).trans hs)]
  have hf : Continuous (fun x : ℝ => x^3 + 3*b*x) := by fun_prop
  have hl : (-R)^3 + 3*b*(-R) ≤ 2*a := by linarith [neg_le_abs (2*a)]
  have hh : 2*a ≤ R^3 + 3*b*R := by linarith [le_abs_self (2*a)]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show -R ≤ R by linarith)
    hf.continuousOn (show 2*a ∈ Set.Icc _ _ from ⟨hl,hh⟩)
  exact ⟨x,hx⟩

def star (ρ b : ℝ) := ρ^2 + b

theorem root_identity (eq : a^2+b^3 = d*m^2) (hρ : ρ^3+3*b*ρ = 2*a) :
    (star ρ b)^2 * (ρ^2 + 4*b) = 4*d*m^2 := by
  unfold star
  linear_combination (ρ^3+3*b*ρ+2*a)*hρ + 4*eq

theorem star_ne (hm : m ≠ 0) (hd : d ≠ 0) (eq : a^2+b^3 = d*m^2)
    (hρ : ρ^3+3*b*ρ = 2*a) : star ρ b ≠ 0 := by
  have h := root_identity eq hρ
  intro hz
  rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hd) (pow_ne_zero 2 hm)) h.symm

def shift (ρ b L y : ℝ) := y + ρ*L/(2*star ρ b)

theorem factor (hρ : ρ^3+3*b*ρ = 2*a) (L y : ℝ) :
    source a b (L+ρ*y) y = L*(L^2 + 3*ρ*L*y + 3*star ρ b*y^2) := by
  unfold source star
  linear_combination y^3*hρ

theorem complete_square (hm : m ≠ 0) (hd : d ≠ 0) (eq : a^2+b^3 = d*m^2)
    (hρ : ρ^3+3*b*ρ = 2*a) (L y : ℝ) :
    source a b (L+ρ*y) y / m^2 =
      d/(star ρ b)^3 * L^3 + 3*star ρ b/m^2 * L*(shift ρ b L y)^2 := by
  have hD := star_ne hm hd eq hρ
  have h : 4*d*m^2 = (star ρ b)^2 * (4*star ρ b - 3*ρ^2) := by
    rw [← root_identity eq hρ]
    unfold star
    ring
  rw [factor hρ]
  unfold shift
  field_simp
  linear_combination -L^3*h

def s (d : ℝ) : ℝ := if 0 < d then 1 else -1
def t (d : ℝ) := |d| ^ ((6 : ℝ)⁻¹)
theorem t_pos (hd : d ≠ 0) : 0 < t d := Real.rpow_pos_of_pos (abs_pos.mpr hd) _
theorem t_six (d : ℝ) : t d ^ 6 = |d| := by
  simpa [t] using Real.rpow_inv_natCast_pow (abs_nonneg d) (by decide : (6 : ℕ) ≠ 0)

theorem s_sq (d : ℝ) : s d ^ 2 = 1 := by unfold s; split <;> norm_num
theorem signed (d : ℝ) : s d ^ 3 * t d ^ 6 = d := by
  rw [t_six]
  unfold s
  split
  · next h => rw [abs_of_pos h]; ring
  · next h => rw [abs_of_nonpos (le_of_not_gt h)]; ring

def standard (d : ℝ) : Cubic ℝ := ⟨1,0,s d,0⟩

theorem standard_eval (d x y : ℝ) : (standard d).eval x y = x^3+3*s d*x*y^2 := by
  simp [standard, Cubic.eval]

theorem rescale (hm : m ≠ 0) (hd : d ≠ 0) {D : ℝ} (hD : D ≠ 0) (L T : ℝ) :
    (standard d).eval (s d*t d^2/D*L) (D/(m*t d)*T) =
      d/D^3*L^3 + 3*D/m^2*L*T^2 := by
  have ht := (t_pos hd).ne'
  rw [standard_eval]
  congr 1
  · field_simp
    linear_combination L^3 * signed d
  · field_simp
    linear_combination L*T^2 * s_sq d

def P (d m r ρ b : ℝ) : BasisMap ℝ :=
  let D := star ρ b
  let α := s d*t d^2/D
  let β := D/(m*t d)
  ⟨α*m, α*(r-ρ), β*(ρ*m/(2*D)), β*(1+ρ*(r-ρ)/(2*D))⟩

theorem P_fst (d m r ρ b x y : ℝ) :
    (P d m r ρ b).fst x y = s d*t d^2/star ρ b*(m*x+(r-ρ)*y) := by
  simp only [P, BasisMap.fst]
  ring

theorem P_snd (d m r ρ b x y : ℝ) :
    (P d m r ρ b).snd x y = star ρ b/(m*t d)*shift ρ b (m*x+(r-ρ)*y) y := by
  simp only [P, BasisMap.snd, shift]
  ring

theorem P_det (hm : m ≠ 0) (hd : d ≠ 0) (hD : star ρ b ≠ 0) (r : ℝ) :
    (P d m r ρ b).det = s d*t d := by
  have ht := (t_pos hd).ne'
  simp only [P, BasisMap.det]
  field_simp
  ring

theorem P_formula (hm : m ≠ 0) (hd : d ≠ 0) (eq : a^2+b^3 = d*m^2)
    (hρ : ρ^3+3*b*ρ = 2*a) (r x y : ℝ) :
    source a b (m*x+r*y) y / m^2 = ((standard d).change (P d m r ρ b)).eval x y := by
  rw [Cubic.eval_change, P_fst, P_snd, rescale hm hd (star_ne hm hd eq hρ),
    ← complete_square hm hd eq hρ]
  rw [show m*x+(r-ρ)*y+ρ*y = m*x+r*y by ring]

theorem P_abs (hm : m ≠ 0) (hd : d ≠ 0) (hD : star ρ b ≠ 0) (r : ℝ) :
    |(P d m r ρ b).det| = t d := by
  rw [P_det hm hd hD, abs_mul, abs_of_pos (t_pos hd)]
  unfold s
  split <;> simp

end Normal

def Cubic.real (F : Cubic ℤ) : Cubic ℝ := ⟨F.A,F.B,F.C,F.D⟩
def BasisMap.real (M : BasisMap ℤ) : BasisMap ℝ := ⟨M.p,M.q,M.u,M.v⟩

theorem Cubic.real_change (F : Cubic ℤ) (M : BasisMap ℤ) :
    (F.change M).real = F.real.change M.real := by
  simp [change, real, BasisMap.real, eval]

theorem Cubic.ext_real {F G : Cubic ℝ} (h : ∀ x y, F.eval x y = G.eval x y) : F = G := by
  obtain ⟨A,B,C,D⟩ := F
  obtain ⟨E,I,J,K⟩ := G
  have h₁ := h 1 0
  have h₂ := h 0 1
  have h₃ := h 1 1
  have h₄ := h 1 (-1)
  simp only [eval] at h₁ h₂ h₃ h₄
  congr 1 <;> linarith

namespace Descent
open Normal
variable {a b d m r : ℤ}

theorem real_eval (z : Descent a b d m r) (hm : 0 < m) (x y : ℝ) :
    (reduced a b m r).real.eval x y =
      source (a : ℝ) b (m*x+r*y) y / (m : ℝ)^2 := by
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hc := congrArg (fun w : ℤ => (w : ℝ)) z.coeffC
  have he := congrArg (fun w : ℤ => (w : ℝ)) z.coeffD
  unfold source at he ⊢
  push_cast at hc he
  apply (eq_div_iff (pow_ne_zero 2 hn)).mpr
  simp only [Cubic.eval, Cubic.real, reduced] at hc he ⊢
  linear_combination 3*(m : ℝ)*x*y^2*hc + y^3*he

/-- Coefficient identity, so H and delta transport too. -/
theorem normal (z : Descent a b d m r) (hm : 0 < m) (hd : d ≠ 0)
    (eq : a^2+b^3 = d*m^2) :
    ∃ ρ : ℝ, ρ^3+3*b*ρ = 2*a ∧ star ρ b ≠ 0 ∧
      (P d m r ρ b).det = s d*t d ∧ |(P d m r ρ b).det| = t d ∧
      (reduced a b m r).real = (standard d).change (P d m r ρ b) := by
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have he : (a : ℝ)^2+(b : ℝ)^3 = (d : ℝ)*(m : ℝ)^2 := by exact_mod_cast eq
  obtain ⟨ρ,hρ⟩ := root_exists a b
  have hD := star_ne hn hdn he hρ
  refine ⟨ρ,hρ,hD,P_det hn hdn hD _,P_abs hn hdn hD _,Cubic.ext_real ?_⟩
  intro x y
  rw [z.real_eval hm, P_formula hn hdn he hρ]

end Descent
end
end SFC3
