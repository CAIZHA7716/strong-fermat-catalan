import Representative

namespace SFC3.UnitCase
variable {a b d z w : ℤ} {G : Cubic ℤ}

def SixForms (d : ℤ) (G : Cubic ℤ) : Prop :=
  G = ⟨0,1,0,d⟩ ∨ G = ⟨1,0,d,0⟩ ∨
    (d = 1 ∧ (G = ⟨1,0,0,2⟩ ∨ G = ⟨1,0,0,-2⟩))

theorem small_square (h : 3*z^2 ≤ 4) : -1 ≤ z ∧ z ≤ 1 := by
  have hz : |z| < 2 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by decide : (0:ℤ) ≤ 2)).mp
    rw [sq_abs]
    linarith
  have := abs_lt.mp hz
  omega

theorem last_coefficients (hd : d = 1 ∨ d = -1) (hz : -1 ≤ z ∧ z ≤ 1)
    (he : w^2+4*z^3 = 4*d) :
    (z = d ∧ w = 0) ∨ (d = 1 ∧ z = 0 ∧ (w = 2 ∨ w = -2)) := by
  have eq : z^3 = z := by
    rcases (show z = -1 ∨ z = 0 ∨ z = 1 by omega) with rfl|rfl|rfl <;> norm_num
  rw [eq] at he
  have hw : |w| < 3 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by decide : (0:ℤ) ≤ 3)).mp
    rw [sq_abs]
    omega
  have hu : w^2 ≤ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg w) (by omega : |w| ≤ 2) 2
    rwa [sq_abs] at h
  have hn := sq_nonneg w
  by_cases hz' : z = d
  · exact Or.inl ⟨hz',sq_eq_zero_iff.mp (by omega)⟩
  have h4 : w^2 = 4 := by omega
  have h0 : (w-2)*(w+2) = 0 := by linear_combination h4
  have := mul_eq_zero.mp h0
  exact Or.inr ⟨by omega,by omega,by omega⟩

/-- The U bound alone forces B = 1 in the zero-leading-coefficient branch. -/
theorem six_forms (hd : d = 1 ∨ d = -1) (h : Representative a b d 1 G) :
    SixForms d G := by
  have hab : |d| = 1 := by rcases hd with rfl|rfl <;> norm_num
  obtain ⟨A,B,C,D⟩ := G
  have hu := h.boundU
  have ha := h.boundA
  have hw := h.window
  have he := h.delta
  simp only [hab,Cubic.U] at hu ha
  simp only [Window] at hw
  rcases hw with ⟨rfl,hB,hC,hCB⟩|⟨hA,hB,hBA⟩
  · simp only [zero_mul,sub_zero] at hu
    have hb := small_square hu
    have eb : B = 1 := by nlinarith only [hb.2,hB]
    subst B
    have hc := h.evenBC (by exact dvd_zero _)
    change (2:ℤ) ∣ 1*C at hc
    have ec : C = 0 := by omega
    subst C
    norm_num [Cubic.delta,Cubic.V,Cubic.U,Cubic.W] at he
    exact Or.inl (by rw [show D = d by omega])
  · have ea : A = 1 := by
      by_contra bad
      have := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) (show 2 ≤ A by omega) 4
      linarith
    subst A
    have eb : B = 0 := by omega
    subst B
    norm_num [Cubic.delta,Cubic.V,Cubic.U,Cubic.W] at he
    norm_num at hu
    have ec := small_square hu
    have eq : D^2+4*C^3 = 4*d := by linear_combination he
    rcases last_coefficients hd ec eq with ⟨rfl,rfl⟩|⟨rfl,rfl,hD⟩
    · exact Or.inr (Or.inl rfl)
    · rcases hD with rfl|rfl <;> simp [SixForms]

end SFC3.UnitCase
