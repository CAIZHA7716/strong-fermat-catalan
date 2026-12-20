import Onelattice
import CountBand

namespace SFC3.Complete
open Signs SFC3.Lattice

def pol (G : Cubic ℤ) (x y r s : ℤ) :=
  G.A*x*x*r + G.B*(x*x*s+2*x*y*r) + G.C*(2*x*y*s+y*y*r) + G.D*y*y*s

theorem diagonal (G : Cubic ℤ) (x y : ℤ) : pol G x y x y = G.eval x y := by
  unfold pol Cubic.eval
  ring

theorem hess (G : Cubic ℤ) (x y : ℤ) :
    (G.B*x+G.C*y)^2-(G.A*x+G.B*y)*(G.C*x+G.D*y) = G.H x y := by
  unfold Cubic.H quad Cubic.U Cubic.V Cubic.W
  ring

def poly (G : Cubic ℤ) (T : BasisMap ℤ) (m : ℤ) : Coeff ℤ :=
  let j := quotient (G.change T) m
  ⟨j.a,j.b,j.c,j.d⟩

theorem poly_formula (G : Cubic ℤ) (T : BasisMap ℤ) (m : ℤ) :
    poly G T m = ⟨pol G T.p T.u T.p T.u / m, 3*pol G T.p T.u T.q T.v / m,
      3*pol G T.q T.v T.p T.u / m, pol G T.q T.v T.q T.v / m⟩ := by
  rw [diagonal,diagonal]
  simp only [poly,quotient,Cubic.change,pol]
  congr 1 <;> ring_nf

variable {G : Cubic ℤ} {T : BasisMap ℤ} {m d g : ℤ}

theorem poly_disc (h : Divides m (G.change T)) (hm : 0 < m)
    (hg : g*|T.det| = m) (hδ : G.delta = 4*d) :
    Count.disc (poly G T m)*g^6 = -108*d*m^2 := by
  have eq : Count.disc (poly G T m) = (quotient (G.change T) m).disc := by
    simp only [Count.disc,poly,Ordinary.disc]; ring
  rw [eq]
  have hq := h.disc_quotient
  rw [Cubic.disc_change,Cubic.disc_formula,hδ] at hq
  apply mul_left_cancel₀ (pow_ne_zero 4 hm.ne')
  calc
    _ = -108*d*(g*|T.det|)^6 := by
      rw [mul_pow,show |T.det|^6 = T.det^6 by exact (Even.pow_abs (by decide : Even 6) _)]
      linear_combination -g^6*hq
    _ = _ := by rw [hg]; ring

theorem poly_value (h : Divides m (G.change T)) (x y : ℤ) :
    G.eval (T.fst x y) (T.snd x y) = m*value (poly G T m) x y := by
  rw [← Cubic.eval_change,h.eval_quotient]
  simp only [poly,value,Ordinary.eval]
  ring

theorem poly_unit (h : Divides m (G.change T)) (hm : 0 < m) {x y : ℤ}
    (he : |G.eval (T.fst x y) (T.snd x y)| = m) :
    |value (poly G T m) x y| = 1 := by
  rw [poly_value h,abs_mul,abs_of_pos hm] at he
  exact mul_left_cancel₀ hm.ne' (he.trans (mul_one _).symm)

theorem real_value {F : Cubic ℤ} (h : Divides m F) (x : ℝ) :
    F.real.eval x 1 = (m:ℝ)*eval (Coeff.real ⟨(quotient F m).a,(quotient F m).b,
      (quotient F m).c,(quotient F m).d⟩) x := by
  have aux : ∀ j : Ordinary, ((j.scale m).a:ℝ)*x^3 + ((j.scale m).b:ℝ)*x^2 +
      ((j.scale m).c:ℝ)*x + ((j.scale m).d:ℝ) =
      (m:ℝ)*eval (Coeff.real ⟨j.a,j.b,j.c,j.d⟩) x := by
    intro j
    simp only [Ordinary.scale,Coeff.real,eval,Int.cast_mul]
    ring
  rw [← aux,h.scale]
  simp [ordinary,Cubic.real,Cubic.eval]

theorem poly_root (h : Divides m (G.change T)) (hm : 0 < m) (α : ℝ) :
    G.real.eval (T.real.fst α 1) (T.real.snd α 1) = 0 ↔ eval (poly G T m).real α = 0 := by
  rw [← Cubic.eval_change,← Cubic.real_change,real_value h,mul_eq_zero,
    or_iff_right (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0)]
  rfl

end SFC3.Complete
