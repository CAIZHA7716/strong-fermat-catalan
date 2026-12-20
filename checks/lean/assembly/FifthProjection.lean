import CycloFiveExtract

/- The coordinates are in the order 1, θ, θ², θ³, θ⁴ with θ⁵ = 2.
   These are integer identities, including when a coordinate vanishes. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace SFC5

structure Coeff where
  a : ℤ
  b : ℤ
  d : ℤ
  e : ℤ
  g : ℤ

def Coeff.square (v : Coeff) : Coeff :=
  ⟨v.a^2 + 4*v.b*v.g + 4*v.d*v.e,
    2*v.a*v.b + 4*v.d*v.g + 2*v.e^2,
    2*v.a*v.d + v.b^2 + 4*v.e*v.g,
    2*v.a*v.e + 2*v.b*v.d + 2*v.g^2,
    2*v.a*v.g + 2*v.b*v.e + v.d^2⟩

/-- Multiplication by θ³+θ²−1. -/
def Coeff.timesU (v : Coeff) : Coeff :=
  ⟨-v.a + 2*v.e + 2*v.d, -v.b + 2*v.g + 2*v.e,
    -v.d + v.a + 2*v.g, -v.e + v.b + v.a, -v.g + v.d + v.b⟩

def line (s t : ℤ) : Coeff := ⟨s,0,0,t,0⟩

variable {s t : ℤ}

theorem even_zero (ht : t ≠ 0) (hs : ¬(2:ℤ) ∣ s)
    (v : Coeff) (h : v.square = line s t) (h1 : v.b = 0) (h2 : v.d = v.e) :
    False := by
  rcases v with ⟨a,b,d,e,g⟩
  change b = 0 at h1
  change d = e at h2
  subst b e
  simp only [Coeff.square, line, Coeff.mk.injEq] at h
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  by_cases hd : d = 0
  · subst d
    have hag : a*g = 0 := by linarith only [h4]
    rcases mul_eq_zero.mp hag with ha|hg
    · exact hs ⟨0, by linarith only [h0, congrArg (fun x : ℤ => x^2) ha]⟩
    · subst g
      exact ht (by linarith only [h3])
  have h5 : d*(d+2*g) = 0 := by linarith only [h1]
  have h6 : d*(a+2*g) = 0 := by linarith only [h2]
  have he := (mul_eq_zero.mp h5).resolve_left hd
  have hf := (mul_eq_zero.mp h6).resolve_left hd
  have ha : a = -(2*g) := by omega
  rw [ha] at h0
  exact hs ⟨2*g^2+2*d^2, by linarith only [h0]⟩

/-- Factor before dividing. No assumption on the second coordinate. -/
theorem unit_coordinates {a b d : ℤ}
    (h1 : a*b = d^2 + 2*b*d)
    (h2 : a^2 - 2*a*d - b^2 + 2*d^2 = 0)
    (h4 : -d^2 + 2*a*d + b^2 + 2*a*b = 0) :
    a = d ∧ b = -d := by
  have h : (a-d)*(a+d+4*b) = 0 := by linarith only [h1,h2,h4]
  have ha : a = d := by
    rcases mul_eq_zero.mp h with h|h
    · exact sub_eq_zero.mp h
    · have hq : (2*d+3*b)^2 + 7*b^2 = 0 := by
        linear_combination 4*b*h - 4*h1
      have hb : b = 0 := by nlinarith [sq_nonneg (2*d+3*b)]
      rw [hb] at hq h
      have hd : d = 0 := by nlinarith
      omega
  subst a
  have h : d*(b+d) = 0 := by linarith only [h1]
  refine ⟨rfl, ?_⟩
  rcases mul_eq_zero.mp h with h|h
  · subst d
    nlinarith
  · omega

theorem odd_zero (hc : IsCoprime s t)
    (v : Coeff) (h : v.square.timesU = line s t) (h1 : v.e = 0) (h2 : v.g = 0) :
    s = 1 ∧ t = 1 := by
  rcases v with ⟨a,b,d,e,g⟩
  change e = 0 at h1
  change g = 0 at h2
  subst e g
  simp only [Coeff.square, Coeff.timesU, line, Coeff.mk.injEq] at h
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  obtain ⟨ha,hb⟩ := unit_coordinates (a:=a) (b:=b) (d:=d)
    (by linarith only [h1]) (by linarith only [h2]) (by linarith only [h4])
  subst a b
  have hs : s = d^2 := by linarith only [h0]
  have ht : t = d^2 := by linarith only [h3]
  rw [hs,ht] at hc ⊢
  have hh : IsUnit (d^2) := hc.isUnit_of_dvd (dvd_refl _)
  rcases Int.isUnit_iff.mp hh with h|h
  · exact ⟨h,h⟩
  · nlinarith [sq_nonneg d]

end SFC5
#print axioms SFC5.even_zero
#print axioms SFC5.odd_zero
