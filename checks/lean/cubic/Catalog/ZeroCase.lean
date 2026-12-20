import Candidates
import Mathlib.Data.Nat.Squarefree

namespace SFC3.Catalog
variable {d : ℤ} {G : Cubic ℤ}

theorem zero_first (hd : d ≠ 0) : Candidate d ⟨0,1,0,d⟩ := by
  have hp : 1 ≤ |d| := by have := abs_pos.mpr hd; omega
  constructor
  · norm_num [Cubic.delta,Cubic.V,Cubic.U,Cubic.W]
  · norm_num
  · norm_num [Cubic.U]
    omega
  · norm_num [Window]

theorem zero_second (h : d % 8 = 5) :
    Candidate d ⟨0,2,1,(d+3)/8⟩ ↔ 12 ≤ |d| := by
  constructor
  · intro c
    have := c.boundU
    norm_num [Cubic.U] at this
    omega
  · intro hd
    constructor
    · norm_num [Cubic.delta,Cubic.U,Cubic.V,Cubic.W]
      omega
    · norm_num
    · norm_num [Cubic.U]
      omega
    · norm_num [Window]

theorem zero_extras (h : d % 8 = 5) :
    ¬ Candidate d ⟨0,2,1,(d+3)/8⟩ ↔ d = -11 ∨ d = -3 ∨ d = 5 := by
  rw [zero_second h]
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd]
    omega
  · rw [abs_of_nonpos hd]
    omega

theorem zero_iff (hd : d ≠ 0) (sf : Squarefree d.natAbs) :
    Candidate d G ∧ G.A = 0 ↔
      G = ⟨0,1,0,d⟩ ∨ (d % 8 = 5 ∧ 12 ≤ |d| ∧ G = ⟨0,2,1,(d+3)/8⟩) := by
  constructor
  · rintro ⟨h,hz⟩
    obtain ⟨a,b,c,t⟩ := G
    change a = 0 at hz
    subst a
    have hf := Cubic.zero_factor h.delta rfl
    change 4*d = b^2*(4*b*t-3*c^2) at hf
    have hw := h.window
    norm_num [Window] at hw
    obtain ⟨hb,hc,hcb⟩ := hw
    have hs := Int.squarefree_natAbs.mp sf
    have h4 : ¬ 4 ∣ d := by
      simpa using Int.squarefree_iff_prime_sq_not_dvd.mp hs 2 Nat.prime_two
    have dv : b ∣ 4 := Squarefree.dvd_of_squarefree_of_mul_dvd_mul_left hs
      ⟨4*b*t-3*c^2,by rw [hf,sq]⟩
    have le := Int.le_of_dvd (by decide : (0 : ℤ) < 4) dv
    have hb' : b = 1 ∨ b = 2 := by
      by_cases he : b = 3
      · subst b
        omega
      by_cases he' : b = 4
      · rw [he'] at hf
        norm_num at hf
        generalize c^2 = z at hf
        omega
      omega
    rcases hb' with eb | eb
    · subst b
      have ec : c = 0 := by
        by_contra ne
        have : c = 1 := by omega
        rw [this] at hf
        norm_num at hf
        omega
      subst c
      norm_num at hf
      left
      rw [show t = d by omega]
    · subst b
      have hu := h.boundU
      norm_num [Cubic.U] at hu
      have ec : c = 1 := by
        by_contra ne
        rcases (show c = 0 ∨ c = 2 by omega) with e|e <;>
          rw [e] at hf <;> norm_num at hf <;> omega
      subst c
      norm_num at hf
      exact Or.inr ⟨by omega,by omega,by rw [show (d+3)/8 = t by omega]⟩
  · rintro (rfl | ⟨h,hl,rfl⟩)
    · exact ⟨zero_first hd,rfl⟩
    · exact ⟨(zero_second h).mpr hl,rfl⟩

end SFC3.Catalog
