import Candidates

namespace SFC3.Catalog

def offset (a b c : ℤ) := if 2 ∣ a then 0 else (b*c)%2
def step (a : ℤ) : ℤ := if 2 ∣ a then 1 else 2
def t (a b c k : ℤ) := offset a b c + step a * k
def Q (a b c k : ℤ) :=
  ((a * t a b c k - b*c) / 2)^2 - (b^2-a*c) * (c^2-b*t a b c k)
def inc (a : ℤ) := 2 * ((a * step a)/2)^2
def Guard (a b c : ℤ) : Prop := 2 ∣ a → 2 ∣ b*c

variable {a b c d z : ℤ}

theorem parity_iff : 2 ∣ a*z-b*c ↔ Guard a b c ∧ ∃ k, z = t a b c k := by
  unfold Guard t offset step
  by_cases h : 2 ∣ a
  · rw [ite_eq_left h,ite_eq_left h]
    have := dvd_mul_of_dvd_left h z
    constructor
    · intro he
      exact ⟨fun _ => by omega,z,by ring⟩
    · rintro ⟨g,_⟩
      have := g h
      omega
  · rw [ite_eq_right h,ite_eq_right h]
    have he : 2 ∣ a*z-z := by
      rw [← sub_one_mul]
      exact dvd_mul_of_dvd_left (by omega) _
    constructor
    · intro hv
      exact ⟨fun h' => (h h').elim,z/2,by omega⟩
    · rintro ⟨_,k,hk⟩
      omega

theorem delta_Q (hg : Guard a b c) (k : ℤ) :
    (Cubic.mk a b c (t a b c k)).delta = 4 * Q a b c k := by
  have hv : 2 ∣ a*t a b c k - b*c := parity_iff.mpr ⟨hg,k,rfl⟩
  have eq : (a*t a b c k-b*c)^2 = (2*((a*t a b c k-b*c)/2))^2 := by
    rw [Int.mul_ediv_cancel' hv]
  simp only [Cubic.delta,Cubic.U,Cubic.V,Cubic.W,Q]
  linear_combination eq

theorem delta_iff :
    (Cubic.mk a b c z).delta = 4*d ↔ Guard a b c ∧ ∃ k, z = t a b c k ∧ Q a b c k = d := by
  constructor
  · intro h
    obtain ⟨hg,k,rfl⟩ := parity_iff.mp (show 2 ∣ a*z-b*c from Cubic.even_V h)
    rw [delta_Q hg] at h
    exact ⟨hg,k,rfl,by omega⟩
  · rintro ⟨hg,k,rfl,eq⟩
    rw [delta_Q hg,eq]

theorem step_even (a : ℤ) : 2 ∣ a * step a := by
  unfold step
  split <;> simp_all

theorem inc_pos (ha : 0 < a) : 0 < inc a := by
  have hs : 0 < step a := by unfold step; split <;> decide
  have hp := mul_pos ha hs
  have he := step_even a
  have hh : 0 < a * step a / 2 := by omega
  exact mul_pos (by decide) (pow_pos hh 2)

theorem inc_scaled (a : ℤ) : 4 * inc a = 2 * (a * step a)^2 := by
  have e := congrArg (fun x : ℤ => x^2) (Int.mul_ediv_cancel' (step_even a))
  unfold inc
  linear_combination 2*e

theorem second_diff (hg : Guard a b c) (k : ℤ) :
    Q a b c (k+2) - 2 * Q a b c (k+1) + Q a b c k = inc a := by
  suffices (Cubic.mk a b c (t a b c (k+2))).delta -
      2*(Cubic.mk a b c (t a b c (k+1))).delta +
      (Cubic.mk a b c (t a b c k)).delta = 4*inc a by
    simp only [delta_Q hg] at this
    omega
  rw [inc_scaled]
  simp only [Cubic.delta,Cubic.U,Cubic.V,Cubic.W,t]
  ring

end SFC3.Catalog
