import FifthLifts

/- Two rational numbers form a rank one integral matrix after clearing
   a single denominator. Bézout supplies the integer scale directly. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SFC5
open FC.Mordell

theorem product_scale (u v : ℚ) {A B C D : ℤ} (ha : A ≠ 0)
    (hb : (A:ℚ)*u = B) (hc : (A:ℚ)*v = C) (hd : (A:ℚ)*u*v = D) :
    ∃ k : ℤ, k ≠ 0 ∧
      A = k*(u.den:ℤ)*v.den ∧ B = k*u.num*(v.den:ℤ) ∧
      C = k*(u.den:ℤ)*v.num ∧ D = k*u.num*v.num := by
  obtain ⟨a,b,hu⟩ := reduced u
  obtain ⟨c,d,hv⟩ := reduced v
  let k := a*c*D + a*d*B + b*c*C + b*d*A
  have hu' : (a*u+b)*(u.den:ℚ) = 1 := by
    rw [add_mul,mul_assoc,coord];exact_mod_cast hu
  have hv' : (c*v+d)*(v.den:ℚ) = 1 := by
    rw [add_mul,mul_assoc,coord];exact_mod_cast hv
  have hk : (k:ℚ) = A*(a*u+b)*(c*v+d) := by
    unfold k; push_cast
    rw [←hb,←hc,←hd];ring
  have he : (A:ℚ) = k*(u.den:ℚ)*v.den := by
    rw [hk,show (A:ℚ)*(a*u+b)*(c*v+d)*u.den*v.den =
      A*((a*u+b)*u.den)*((c*v+d)*v.den) by ring,hu',hv'];ring
  have he' : A=k*(u.den:ℤ)*v.den := by exact_mod_cast he
  refine ⟨k,?_,he',?_,?_,?_⟩
  · intro e;apply ha;rw [he',e];ring
  · have e : (B:ℚ)=k*(u.num:ℚ)*v.den := by rw [←hb,he,←coord];ring
    exact_mod_cast e
  · have e : (C:ℚ)=k*(u.den:ℚ)*v.num := by rw [←hc,he,←coord];ring
    exact_mod_cast e
  · have e : (D:ℚ)=k*(u.num:ℚ)*v.num := by rw [←hd,he,←coord,←coord];ring
    exact_mod_cast e

theorem drop_factor {k a b N : ℤ} (hk : k ≠ 0) (h : (k*a*b)^2 ≤ N) :
    (a*b)^2 ≤ N := by
  rw [mul_assoc,mul_pow] at h
  have hp : 1 ≤ k^2 := by have := sq_pos_of_ne_zero hk;omega
  exact le_trans (le_mul_of_one_le_left (sq_nonneg _) hp) h

theorem small_pair (u v : ℚ) {A B C D N : ℤ} (ha : A ≠ 0)
    (hb : (A:ℚ)*u = B) (hc : (A:ℚ)*v = C) (hd : (A:ℚ)*u*v = D)
    (hA : A^2 ≤ N) (hB : B^2 ≤ N) (hC : C^2 ≤ N) (hD : D^2 ≤ N) :
    (H (u^2))^2 ≤ N ∨ (H (v^2))^2 ≤ N := by
  obtain ⟨k,hk,e,f,g,h⟩ := product_scale u v ha hb hc hd
  rw [e] at hA
  rw [f] at hB
  rw [g] at hC
  rw [h] at hD
  have hh : (H u * H v)^2 ≤ N := by
    unfold H
    rcases max_choice |u.num| (u.den:ℤ) with hu|hu <;>
      rcases max_choice |v.num| (v.den:ℤ) with hv|hv <;>
      rw [hu,hv,mul_pow] <;> try simp only [sq_abs]
    · simpa only [mul_pow] using drop_factor hk hD
    · simpa only [mul_pow] using drop_factor hk hB
    · simpa only [mul_pow] using drop_factor hk hC
    · simpa only [mul_pow] using drop_factor hk hA
  rw [Hsq,Hsq]
  rcases le_total (H u) (H v) with e|e
  · left
    apply le_trans _ hh
    rw [sq (H u)]
    exact pow_le_pow_left₀ (mul_self_nonneg _) (mul_le_mul_of_nonneg_left e (Hpos u).le) _
  · right
    apply le_trans _ hh
    rw [sq (H v)]
    exact pow_le_pow_left₀ (mul_self_nonneg _) (mul_le_mul_of_nonneg_right e (Hpos v).le) _

theorem four_bounds (m n l : ℤ)
    (he : l^2 = -m^4+10*m^2*n^2-5*n^4) :
    let K := 5*(m^4+5*n^4)
    (n^2-m^2)^2 ≤ K ∧ (2*m*n+l)^2 ≤ K ∧
    (2*m*n-l)^2 ≤ K ∧ (5*n^2-m^2)^2 ≤ K := by
  dsimp
  have h₁ : 0 ≤ m^2*n^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h₂ : 0 ≤ m^4 := by positivity
  have h₃ : 0 ≤ n^4 := by positivity
  have h : (2*m*n+l)^2+(2*m*n-l)^2 ≤ 5*(m^4+5*n^4) := by
    linarith only [he,h₃,sq_nonneg (m^2-2*n^2)]
  exact ⟨by linarith only [h₁,h₂,h₃], by linarith only [h,sq_nonneg (2*m*n-l)],
    by linarith only [h,sq_nonneg (2*m*n+l)], by linarith only [h₁,h₂]⟩

end SFC5
#print axioms SFC5.small_pair
#print axioms SFC5.four_bounds
