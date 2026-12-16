import MarksMore
import Mathlib.Data.Rat.Lemmas

/-! If a mark in the D cover at negative C is rational, then
-C/A is three times a rational square. Since A is a square, the
exceptional bases of exponent 13 are exactly of the required shape 3u²
as a necessary condition. The converse is not used. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FC.Thirteen
open Mark

def Shape (c : ℕ) := ∃ u : ℕ, c=3*u^2

def Negative (a c : ℕ) :=
  ∀ ζ U r : ℂ, standard ζ → r^2*(a:ℂ)^2= -(c:ℂ)^13 →
    U^3*(1-r)=1+r → ¬ RationalPoint ζ U

theorem trace_ratio {T r x : ℂ} (ht : T≠0) (hx : x=T+T⁻¹)
    (he : T*(1-r)=1+r) : (x+2)*r^2=x-2 := by
  have hx' : T*x=T^2+1 := by rw [hx,mul_add,mul_inv_cancel₀ ht];ring
  apply mul_left_cancel₀ ht
  linear_combination (r^2-1)*hx' - ((T+1)*r+(T-1))*he

theorem rational_square {a c : ℕ} {x s : ℚ}
    (ha : 0<a) (hc : 0<c) (hs : 4-x^2=3*s^2)
    (h : ((x^3-3*x)+2)*(c:ℚ)^13=(2-(x^3-3*x))*(a:ℚ)^2) :
    IsSquare (3*c:ℕ) := by
  let t := x^3-3*x
  have he : (t+2)*(c:ℚ)^13=(2-t)*(a:ℚ)^2 := h
  have ht : t+2≠0 := by
    intro ht
    rw [ht,zero_mul] at he
    exact (show 0<(2-t)*(a:ℚ)^2 from mul_pos (by linarith) (by positivity)).ne he
  have h1 : (2-t)*(t+2)=3*(s*(x^2-1))^2 := by
    unfold t
    linear_combination (x^2-1)^2*hs
  apply Rat.isSquare_natCast_iff.mp
  let r : ℚ := 3*a*s*(x^2-1)/((t+2)*c^6)
  refine ⟨r,?_⟩
  push_cast
  unfold r
  have hc0 : (c:ℚ)≠0 := by positivity
  field_simp
  linear_combination (t+2)*he + (a:ℚ)^2*h1

theorem shape_of_square {c : ℕ} (h : IsSquare (3*c)) : Shape c := by
  obtain ⟨n,hn⟩ := h
  have hd : 3∣n*n := hn ▸ dvd_mul_right 3 c
  obtain ⟨u,hu⟩ := (Nat.prime_three.dvd_mul.mp hd).elim id id
  refine ⟨u,?_⟩
  rw [hu] at hn
  nlinarith only [hn]

theorem shape_or_negative {a c : ℕ} (ha : 0<a) (hc : 0<c) : Shape c ∨ Negative a c := by
  by_cases h : Shape c
  · exact Or.inl h
  right
  intro ζ U r hζ hr he hp
  obtain ⟨hu,_,x,s,hx,hs⟩ := trace_of_rational hζ hp
  have ht := trace_ratio (pow_ne_zero 3 hu) (trace3 hu hx) he
  apply h
  apply shape_of_square
  apply rational_square ha hc hs
  apply Rat.cast_injective (α:=ℂ)
  push_cast at ht ⊢
  linear_combination ((x:ℂ)^3-3*x+2)*hr - (a:ℂ)^2*ht

end FC.Thirteen
#print axioms FC.Thirteen.shape_or_negative
