import Cubic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination

namespace SFC3

variable {a b d m r : ℤ}

def source {R : Type*} [CommRing R] (a b x y : R) := x^3 + 3*b*x*y^2 - 2*a*y^3

def reduced (a b m r : ℤ) : Cubic ℤ :=
  ⟨m, r, (r^2+b)/m, source a b r 1 / m^2⟩

theorem lift_exists (a : ℤ) (cop : Int.gcd b m = 1) :
    ∃ r : ℤ, b*r ≡ a [ZMOD m^2] := by
  have hp : IsCoprime b (m^2) := (Int.isCoprime_iff_gcd_eq_one.mpr cop).pow_right
  obtain ⟨u,v,h⟩ := hp
  refine ⟨u*a, Int.modEq_iff_dvd.mpr ⟨v*a, ?_⟩⟩
  linear_combination -a*h

/-- Both numerators are multiples of m², even for arbitrary d. -/
theorem numerators (eq : a^2+b^3 = d*m^2) (cop : Int.gcd b m = 1)
    (hr : b*r ≡ a [ZMOD m^2]) :
    m^2 ∣ r^2+b ∧ m^2 ∣ source a b r 1 := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hr.symm
  have hc : m^2 ∣ r^2+b := by
    have hp : IsCoprime (m^2) (b^2) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr cop).symm.pow_left.pow_right
    apply hp.dvd_of_dvd_mul_left
    refine ⟨d + k*(b*r+a), ?_⟩
    linear_combination eq + (b*r+a)*hk
  refine ⟨hc, ?_⟩
  obtain ⟨n,hn⟩ := hc
  refine ⟨r*n+2*k, ?_⟩
  unfold source
  linear_combination r*hn + 2*hk

structure Descent (a b d m r : ℤ) : Prop where
  lift : b*r ≡ a [ZMOD m^2]
  coeffC : m*(reduced a b m r).C = r^2+b
  coeffD : m^2*(reduced a b m r).D = source a b r 1
  multiple : m ∣ (reduced a b m r).C
  residue : b^3*(reduced a b m r).D ≡ a*d [ZMOD m^2]
  subst : ∀ x y : ℤ, m^2*(reduced a b m r).eval x y = source a b (m*x+r*y) y
  delta : (reduced a b m r).delta = 4*d
  values : (reduced a b m r).eval 1 0 = m ∧ (reduced a b m r).H 1 0 = -b

/-- The residue formula is stated without a modular denominator. -/
theorem D_residue (hm : m ≠ 0) (eq : a^2+b^3 = d*m^2)
    (hr : b*r ≡ a [ZMOD m^2]) {D : ℤ} (hD : m^2*D = source a b r 1) :
    b^3*D ≡ a*d [ZMOD m^2] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hr.symm
  apply Int.ModEq.symm
  refine Int.modEq_iff_dvd.mpr ⟨3*d*k+3*a*k^2+m^2*k^3, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hm)
  unfold source at hD
  let t := a+m^2*k
  have h : b*r = t := by unfold t; linear_combination hk
  calc
    _ = (b*r)^3 + 3*b^3*(b*r) - 2*a*b^3 - m^2*(a*d) := by
      linear_combination b^3*hD
    _ = _ := by rw [h]; unfold t; linear_combination (a+3*m^2*k)*eq

theorem descend_at (hm : 0 < m) (eq : a^2+b^3 = d*m^2)
    (cop : Int.gcd b m = 1) (hr : b*r ≡ a [ZMOD m^2]) : Descent a b d m r := by
  obtain ⟨hc,hd⟩ := numerators eq cop hr
  have hC : m*(reduced a b m r).C = r^2+b :=
    Int.mul_ediv_cancel' (dvd_trans (dvd_pow_self m (by decide : 2 ≠ 0)) hc)
  have hD : m^2*(reduced a b m r).D = source a b r 1 := Int.mul_ediv_cancel' hd
  have hU : (reduced a b m r).U = -b := by
    change r^2 - m*(reduced a b m r).C = -b
    rw [hC]; ring
  refine ⟨hr,hC,hD,?_,D_residue hm.ne' eq hr hD,?_,?_,?_⟩
  · obtain ⟨n,hn⟩ := hc
    refine ⟨n, mul_left_cancel₀ hm.ne' ?_⟩
    rw [hC,hn]; ring
  · intro x y
    unfold Cubic.eval
    change m^2*(m*x^3+3*r*x^2*y+3*(reduced a b m r).C*x*y^2+
      (reduced a b m r).D*y^3) = _
    unfold source at hD ⊢
    linear_combination 3*m*x*y^2*hC + y^3*hD
  · have hJ : (reduced a b m r).J = -2*a := by
      change 2*r^3 - 3*m*r*(reduced a b m r).C + m^2*(reduced a b m r).D = _
      unfold source at hD
      linear_combination hD - 3*r*hC
    have h := (reduced a b m r).syzygy
    rw [hJ,hU] at h
    change (-2*a)^2 = 4*(-b)^3 + (reduced a b m r).delta*m^2 at h
    apply mul_right_cancel₀ (pow_ne_zero 2 hm.ne')
    linear_combination 4*eq - h
  · simp [Cubic.eval, Cubic.H, quad, hU, show (reduced a b m r).A = m from rfl]

theorem descend (hm : 0 < m) (eq : a^2+b^3 = d*m^2)
    (cop : Int.gcd b m = 1) : ∃ r, Descent a b d m r := by
  obtain ⟨r,hr⟩ := lift_exists a cop
  exact ⟨r, descend_at hm eq cop hr⟩

theorem primitive (M : BasisMap ℤ) (h : M.det = 1 ∨ M.det = -1) :
    ∃ x y, Int.gcd x y = 1 ∧ M.fst x y = 1 ∧ M.snd x y = 0 := by
  have hs : M.det^2 = 1 := by rcases h with e|e <;> rw [e] <;> norm_num
  have hx : M.fst (M.det*M.v) (-M.det*M.u) = 1 := by
    rw [← hs]; unfold BasisMap.fst BasisMap.det; ring
  refine ⟨_,_, Int.isCoprime_iff_gcd_eq_one.mp ⟨M.p,M.q,hx⟩,hx,?_⟩
  unfold BasisMap.snd
  ring

theorem Descent.unimodular (z : Descent a b d m r) (M : BasisMap ℤ)
    (h : M.det = 1 ∨ M.det = -1) :
    let G := (reduced a b m r).change M
    G.delta = 4*d ∧ ∃ x y, Int.gcd x y = 1 ∧ G.eval x y = m ∧ G.H x y = -b := by
  obtain ⟨x,y,hg,hx,hy⟩ := primitive M h
  have hs : M.det^2 = 1 := by rcases h with e|e <;> rw [e] <;> norm_num
  have ht : M.det^6 = 1 := by rw [show 6 = 2*3 from rfl, pow_mul, hs, one_pow]
  dsimp only
  refine ⟨?_, x,y,hg,?_,?_⟩
  · rw [Cubic.delta_change, ht, one_mul, z.delta]
  · rw [Cubic.eval_change,hx,hy,z.values.1]
  · rw [Cubic.H_change,hx,hy,z.values.2,hs,one_mul]

end SFC3
