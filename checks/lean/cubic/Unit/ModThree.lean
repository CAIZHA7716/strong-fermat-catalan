import PureCubic

namespace SFC3.UnitCase.Triple

theorem u_two : u^2 = (⟨1,-2,1⟩ : Triple) := by
  rw [sq,mul_def]
  norm_num [prod,u]

theorem u_three : u^3 = (⟨1,3,-3⟩ : Triple) := by
  rw [show 3 = 2+1 by rfl,pow_succ,u_two,mul_def]
  norm_num [prod,u]

theorem residue (n : ℕ) :
    (u^(3*n)).a % 9 = 1 ∧ (u^(3*n)).b % 9 = (3*(n:ℤ))%9 ∧
      (u^(3*n)).c % 9 = (-3*(n:ℤ))%9 := by
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    rw [Nat.mul_succ,pow_add,u_three,mul_def]
    simp only [prod]
    omega

/-- A common positive factor p divisible by three, after which c and b-c
are both nonzero modulo three. -/
def Shape (z : Triple) : Prop :=
  ∃ p b c : ℤ, 0 < p ∧ 3 ∣ p ∧ z.b = p*b ∧ z.c = p*c ∧
    c % 3 ≠ 0 ∧ (b-c) % 3 ≠ 0

theorem base_shape {n : ℕ} (hn : ¬3 ∣ n) : Shape (u^(3*n)) := by
  have h := residue n
  refine ⟨3,(u^(3*n)).b/3,(u^(3*n)).c/3,?_⟩
  omega

theorem cube_bc (z : Triple) :
    (z^3).b = 3*(z.a^2*z.b + 2*z.b^2*z.c + 2*z.a*z.c^2) ∧
    (z^3).c = 3*(z.a^2*z.c + 2*z.b*z.c^2 + z.a*z.b^2) := by
  rw [show 3 = 2+1 by rfl,pow_succ,sq,mul_def,mul_def]
  simp only [prod]
  constructor <;> ring

theorem Shape.cube {z : Triple} (h : Shape z) (ha : z.a % 3 = 1) : Shape (z^3) := by
  obtain ⟨p,b,c,hp,hp3,hb,hc,hn,hd⟩ := h
  let B := z.a^2*b + 2*p^2*b^2*c + 2*z.a*p*c^2
  let C := z.a^2*c + 2*p^2*b*c^2 + z.a*p*b^2
  have hsq : 3 ∣ z.a^2 - 1 := by
    rw [show z.a^2-1 = (z.a-1)*(z.a+1) by ring]
    exact dvd_mul_of_dvd_left (by omega) _
  have hB : 3 ∣ B-b := by
    rw [show B-b = (z.a^2-1)*b+p*(2*p*b^2*c+2*z.a*c^2) by unfold B; ring]
    exact dvd_add (hsq.mul_right _) (hp3.mul_right _)
  have hC : 3 ∣ C-c := by
    rw [show C-c = (z.a^2-1)*c+p*(2*p*b*c^2+z.a*b^2) by unfold C; ring]
    exact dvd_add (hsq.mul_right _) (hp3.mul_right _)
  refine ⟨3*p,B,C,by omega,dvd_mul_right _ _,?_,?_,by omega,by omega⟩
  · rw [(cube_bc z).1,hb,hc]
    unfold B
    ring
  · rw [(cube_bc z).2,hb,hc]
    unfold C
    ring

theorem shape (n : ℕ) (hn : 0 < n) : Shape (u^(3*n)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : 3 ∣ n
    · obtain ⟨k,rfl⟩ := hd
      have h := ih k (by omega) (by omega)
      have hr := residue k
      rw [show 3*(3*k) = 3*k*3 by omega,pow_mul]
      exact h.cube (by omega)
    · exact base_shape hd

theorem Shape.nonzero {z : Triple} (h : Shape z) : z.c ≠ 0 ∧ (z*u).c ≠ 0 := by
  obtain ⟨p,b,c,hp,_,hb,hc,hn,hd⟩ := h
  have he : (z*u).c = p*(b-c) := by simp only [mul_def,prod,u,hb,hc]; ring
  rw [hc,he]
  exact ⟨mul_ne_zero hp.ne' (by omega),mul_ne_zero hp.ne' (by omega)⟩

theorem third_case (n : ℕ) : (u^(3*n+2)).c ≠ 0 := by
  have h := residue n
  rw [pow_add,u_two,mul_def]
  simp only [prod]
  omega

theorem power_u {n : ℕ} (hc : (u^n).c = 0) : n = 0 ∨ n = 1 := by
  let k := n/3
  have split : n = 3*k ∨ n = 3*k+1 ∨ n = 3*k+2 := by unfold k; omega
  by_cases h : k = 0
  · have he := third_case k
    rcases split with e|e|e
    · omega
    · omega
    · exact False.elim (he (e ▸ hc))
  have hs := (shape k (by omega)).nonzero
  rcases split with e|e|e
  · rw [e] at hc
    exact False.elim (hs.1 hc)
  · rw [e,pow_succ] at hc
    exact False.elim (hs.2 hc)
  · rw [e] at hc
    exact False.elim (third_case k hc)

theorem power_v_pos (n : ℕ) :
    0 < (v^(n+1)).a ∧ 0 < (v^(n+1)).b ∧ 0 < (v^(n+1)).c := by
  induction n with
  | zero => norm_num [v]
  | succ n ih =>
    rw [pow_succ v (n+1),mul_def]
    simp only [prod,show v.a = 1 by rfl,show v.b = 1 by rfl,show v.c = 1 by rfl]
    omega

end SFC3.UnitCase.Triple
