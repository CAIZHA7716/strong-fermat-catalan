import BinaryUnit
import SixForms

namespace SFC3.UnitCase
variable {a b d x y : ℤ} {G : Cubic ℤ}

theorem factor_y (hd : d = 1 ∨ d = -1) (he : 3*x^2*y+d*y^3 = 1) :
    x^2-d*y^2 = -d := by
  have h : y*(3*x^2+d*y^2) = 1 := by linear_combination he
  have hy := Int.eq_one_or_neg_one_of_mul_eq_one h
  have hs : y^2 = 1 := by rcases hy with rfl|rfl <;> norm_num
  rw [hs,mul_one] at h ⊢
  have hu := Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact h :
    (3*x^2+d)*y = 1)
  omega

theorem factor_x (hd : d = 1 ∨ d = -1) (he : x^3+3*d*x*y^2 = 1) :
    -d*x^2+d^2*y^2 = -d := by
  have h : x*(x^2+3*d*y^2) = 1 := by linear_combination he
  have hx := Int.eq_one_or_neg_one_of_mul_eq_one h
  have hs : x^2 = 1 := by rcases hx with rfl|rfl <;> norm_num
  rw [hs] at h ⊢
  have hu := Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact h :
    (1+3*d*y^2)*x = 1)
  rcases hd with rfl|rfl <;> norm_num at hu ⊢ <;> omega

theorem unit_H (hd : d = 1 ∨ d = -1) (hf : SixForms d G) (he : G.eval x y = 1) :
    G.H x y = -d ∨ G.H x y = 0 ∨ (d = 1 ∧ G.H x y = 2) := by
  rcases hf with rfl | rfl | ⟨rfl,rfl|rfl⟩
  · left
    have e : 3*x^2*y+d*y^3 = 1 := by simp only [Cubic.eval] at he; linear_combination he
    simp only [Cubic.H,quad,Cubic.U,Cubic.V,Cubic.W]
    linear_combination factor_y hd e
  · left
    have e : x^3+3*d*x*y^2 = 1 := by simp only [Cubic.eval] at he; linear_combination he
    simp only [Cubic.H,quad,Cubic.U,Cubic.V,Cubic.W]
    linear_combination factor_x hd e
  · have e : x^3+2*y^3 = 1 := by simp only [Cubic.eval] at he; linear_combination he
    rcases binary_unit.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [Cubic.H,quad,Cubic.U,Cubic.V,Cubic.W]
  · have e : x^3+2*(-y)^3 = 1 := by simp only [Cubic.eval] at he; linear_combination he
    rcases binary_unit.mp e with ⟨rfl,h⟩|⟨rfl,h⟩
    · rw [show y = 0 by omega]
      norm_num [Cubic.H,quad,Cubic.U,Cubic.V,Cubic.W]
    · rw [show y = -1 by omega]
      norm_num [Cubic.H,quad,Cubic.U,Cubic.V,Cubic.W]

theorem unit_case (ha : 0 < a) (hb : b ≠ 0) (hd : d = 1 ∨ d = -1)
    (eq : a^2+b^3 = d) : a = 3 ∧ b = -2 ∧ d = 1 := by
  have hn : d ≠ 0 := by omega
  obtain ⟨G,hG⟩ := integer_representative (by decide : (0:ℤ) < 1) hn
    (by simpa using eq : a^2+b^3 = d*1^2) (by simp)
  obtain ⟨x,y,_,hf,hh⟩ := hG.target
  rcases unit_H hd (six_forms hd hG) hf with h|h|⟨h1,h2⟩
  · have hbd : b = d := by omega
    rw [hbd,show d^3 = d by rcases hd with rfl|rfl <;> norm_num] at eq
    nlinarith
  · omega
  · have hb' : b = -2 := by omega
    rw [h1,hb'] at eq
    exact ⟨by nlinarith,hb',h1⟩

theorem abs_one (ha : 0 < a) (hb : b ≠ 0) (hd : |d| = 1)
    (eq : a^2+b^3 = d) : a = 3 ∧ b = -2 ∧ d = 1 := by
  apply unit_case ha hb _ eq
  rcases le_total 0 d with h|h
  · exact Or.inl ((abs_of_nonneg h).symm.trans hd)
  · rw [abs_of_nonpos h] at hd
    omega

end SFC3.UnitCase
