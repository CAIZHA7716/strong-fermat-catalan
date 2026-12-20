import PrimeRows

namespace SFC3.Lattice

structure Ordinary where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Ordinary.eval (J : Ordinary) (x y : ℤ) :=
  J.a*x^3 + J.b*x^2*y + J.c*x*y^2 + J.d*y^3

def Ordinary.disc (J : Ordinary) := J.b^2*J.c^2 - 4*J.a*J.c^3 -
  4*J.b^3*J.d - 27*J.a^2*J.d^2 + 18*J.a*J.b*J.c*J.d

def Ordinary.scale (J : Ordinary) (m : ℤ) : Ordinary := ⟨m*J.a,m*J.b,m*J.c,m*J.d⟩
def ordinary (G : Cubic ℤ) : Ordinary := ⟨G.A,3*G.B,3*G.C,G.D⟩
def quotient (G : Cubic ℤ) (m : ℤ) : Ordinary :=
  ⟨G.A/m,(3*G.B)/m,(3*G.C)/m,G.D/m⟩

variable {G : Cubic ℤ} {P : BasisMap ℤ} {m x y d : ℤ}

theorem sample_coefficients (G : Cubic ℤ) (P : BasisMap ℤ) :
    let a := G.eval P.p P.u
    let d := G.eval P.q P.v
    let s := G.eval (P.p+P.q) (P.u+P.v)-a-d
    let h := G.eval (P.p-P.q) (P.u-P.v)-a+d
    ordinary (G.change P) = ⟨a,(s-h)/2,(s+h)/2,d⟩ ∧ 2 ∣ s-h ∧ 2 ∣ s+h := by
  have ep := G.eval_change P 1 1
  have em := G.eval_change P 1 (-1)
  simp only [BasisMap.fst,BasisMap.snd,mul_one,mul_neg_one,← sub_eq_add_neg] at ep em
  have hs : ∀ H : Cubic ℤ, H.eval 1 1 - H.A - H.D = 3*H.B+3*H.C := by
    intro H; unfold Cubic.eval; ring
  have hh : ∀ H : Cubic ℤ, H.eval 1 (-1) - H.A + H.D = -3*H.B+3*H.C := by
    intro H; unfold Cubic.eval; ring
  change (ordinary (G.change P) = _ ∧ _)
  rw [← ep,← em]
  generalize he : G.change P = H
  have ha : G.eval P.p P.u = H.A := by rw [← he]; rfl
  have hd : G.eval P.q P.v = H.D := by rw [← he]; rfl
  rw [ha,hd,hs,hh]
  unfold ordinary
  refine ⟨?_,by omega,by omega⟩
  congr 1 <;> omega

theorem Divides.scale (h : Divides m G) : (quotient G m).scale m = ordinary G := by
  simp only [quotient,Ordinary.scale,ordinary,Int.mul_ediv_cancel' h.a,Int.mul_ediv_cancel' h.b,
    Int.mul_ediv_cancel' h.c,Int.mul_ediv_cancel' h.d]

theorem Divides.eval_quotient (h : Divides m G) (x y : ℤ) :
    G.eval x y = m*(quotient G m).eval x y := by
  change (ordinary G).eval x y = _
  rw [← h.scale]
  simp only [Ordinary.eval,Ordinary.scale]
  ring

theorem Divides.disc_quotient (h : Divides m G) :
    G.disc = m^4*(quotient G m).disc := by
  change (ordinary G).disc = _
  rw [← h.scale]
  simp only [Ordinary.disc,Ordinary.scale]
  ring

variable {ι : Type*} [Fintype ι] {p e : ι → ℕ} {R : ι → Row}

theorem Factors.determinant (h : Factors p e) (f : ∀ i, Fits G (p i) (e i) (R i))
    (hc : Certificate R P) :
    (Int.gcd (target p e) 3 : ℤ) * |P.det| = target p e := by
  rw [← h.correction,hc.det,h.volume_eq f]

theorem Factors.discriminant (h : Factors p e) (f : ∀ i, Fits G (p i) (e i) (R i))
    (hc : Certificate R P) (hd : G.delta = 4*d) :
    let m := target p e
    let J := quotient (G.change P) m
    J.disc * (Int.gcd m 3 : ℤ)^6 = -108*d*m^2 := by
  let m := target p e
  let g : ℤ := Int.gcd m 3
  let J := quotient (G.change P) m
  have eq : g*|P.det| = m := h.determinant f hc
  have hq : (G.change P).disc = m^4*J.disc := (h.coeffs f hc.toColumns).disc_quotient
  rw [Cubic.disc_change,Cubic.disc_formula,hd] at hq
  change J.disc*g^6 = -108*d*m^2
  apply mul_left_cancel₀ (pow_ne_zero 4 (show m ≠ 0 from h.target_pos.ne'))
  calc
    _ = -108*d*(g*|P.det|)^6 := by
      rw [mul_pow,show |P.det|^6 = P.det^6 by exact (Even.pow_abs (by decide : Even 6) _)]
      linear_combination -g^6*hq
    _ = _ := by rw [eq]; ring

/-- A target vector chooses local rows. Every certified basis of those rows
    recovers it uniquely, with coprime coordinates and a quotient value of absolute value 1. -/
theorem Factors.recover (h : Factors p e) (hf : |G.eval x y| = target p e)
    (hh : ∀ i, ¬ (p i:ℤ) ∣ G.H x y) (hz : Int.gcd x y = 1) :
    ∃ R : ι → Row, (∀ i, Fits G (p i) (e i) (R i)) ∧ Good R ∧ InL R x y ∧
      ∀ P, Certificate R P →
        Divides (target p e) (G.change P) ∧
          ∃! z : ℤ × ℤ, Represents P x y z ∧ Int.gcd z.1 z.2 = 1 ∧
            |(quotient (G.change P) (target p e)).eval z.1 z.2| = 1 := by
  have hd : target p e ∣ G.eval x y := by rw [← hf,abs_dvd]
  obtain ⟨R,f,mem⟩ := h.rows hd hh
  have hr := h.good f
  refine ⟨R,f,hr,mem,fun P hc => ?_⟩
  have he := h.coeffs f hc.toColumns
  obtain ⟨z,⟨hz',hcop⟩,hu⟩ := (hc.primitive_iff hr hz).mp mem
  refine ⟨he,z,⟨hz',hcop,?_⟩,fun w hw => hu w ⟨hw.1,hw.2.1⟩⟩
  have eval := he.eval_quotient z.1 z.2
  rw [Cubic.eval_change,hz'.1,hz'.2] at eval
  rw [eval,abs_mul,abs_of_pos h.target_pos] at hf
  exact mul_left_cancel₀ h.target_pos.ne' (hf.trans (mul_one _).symm)

end SFC3.Lattice
