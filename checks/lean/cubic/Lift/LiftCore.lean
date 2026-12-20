import Cubic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination

namespace SFC3.Lift

def g (p : ℕ) : ℤ := if p = 3 then 3 else 1
def F (G : Cubic ℤ) (t : ℤ) := G.eval 1 t
def L (G : Cubic ℤ) (t : ℤ) := G.B + 2*G.C*t + G.D*t^2
def slope (G : Cubic ℤ) (p : ℕ) (t : ℤ) := (3 / g p) * L G t

structure Initial (G : Cubic ℤ) (p : ℕ) (t : ℤ) : Prop where
  root : g p * p ∣ F G t
  unitH : ¬ (p : ℤ) ∣ G.H 1 t

variable {G : Cubic ℤ} {p k : ℕ} {s t x y M : ℤ}

theorem g_pos (p : ℕ) : 0 < g p := by unfold g; split <;> decide
theorem g_dvd (p : ℕ) : g p ∣ (p:ℤ) := by unfold g; split <;> simp_all
theorem g_mul (p : ℕ) : g p * (3 / g p) = 3 := by unfold g; split <;> decide

theorem cop (hp : p.Prime) (hx : ¬ (p:ℤ) ∣ x) : IsCoprime (p:ℤ) x := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  exact hp.coprime_iff_not_dvd.mpr (fun h => hx (Int.ofNat_dvd_left.mpr h))

theorem factor_unit (hp : p.Prime) : ¬ (p:ℤ) ∣ (3 / g p) := by
  by_cases h : p = 3
  · subst p
    decide
  · rw [g,ite_eq_right h,Int.ediv_one]
    intro hd
    have h3 : p ∣ 3 := Int.ofNat_dvd_left.mp hd
    exact h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)

theorem hessian (G : Cubic ℤ) (t : ℤ) :
    G.H 1 t = L G t ^ 2 - F G t * (G.C + G.D*t) := by
  unfold L F Cubic.H quad Cubic.U Cubic.V Cubic.W Cubic.eval
  ring

theorem Initial.unitSlope (h : Initial G p t) (hp : p.Prime) :
    ¬ (p:ℤ) ∣ slope G p t := by
  intro hv
  have hl := (cop hp (factor_unit hp)).dvd_of_dvd_mul_left hv
  have hf := dvd_trans (dvd_mul_left (p:ℤ) (g p)) h.root
  apply h.unitH
  rw [hessian,sq]
  exact dvd_sub (hl.mul_right _) (hf.mul_right _)

theorem slope_mod (G : Cubic ℤ) (h : (p:ℤ) ∣ s-t) :
    (p:ℤ) ∣ slope G p s - slope G p t := by
  refine dvd_trans h ⟨(3/g p)*(2*G.C+G.D*(s+t)),?_⟩
  unfold slope L
  ring

theorem H_mod (G : Cubic ℤ) (h : (p:ℤ) ∣ y-x*t) :
    (p:ℤ) ∣ G.H x y - x^2 * G.H 1 t := by
  refine dvd_trans h ⟨G.W*(y+x*t)-G.V*x,?_⟩
  unfold Cubic.H quad
  ring

/-- Exact expansion in the displacement from the line y = x*t. -/
theorem expansion (G : Cubic ℤ) (x t r : ℤ) :
    G.eval x (x*t+r) = x^3 * F G t + 3*x^2*L G t*r +
        3*x*(G.C+G.D*t)*r^2 + G.D*r^3 := by
  unfold F L Cubic.eval
  ring

/-- Even at 3 the quotient after removing g*r has the indicated residue. -/
theorem divided (G : Cubic ℤ) (x t : ℤ) {r : ℤ} (hr : (p:ℤ) ∣ r) :
    ∃ w : ℤ, G.eval x (x*t+r) = x^3 * F G t +
      g p * r * (x^2 * slope G p t + p*w) := by
  obtain ⟨q,hq⟩ := hr
  obtain ⟨v,hv⟩ := (g_dvd p).trans (show (p:ℤ) ∣ r from ⟨q,hq⟩)
  refine ⟨q*((3/g p)*x*(G.C+G.D*t)+G.D*v),?_⟩
  rw [expansion]
  unfold slope
  calc
    _ = x^3 * F G t + g p * r * (x^2 * ((3/g p)*L G t) +
        r*((3/g p)*x*(G.C+G.D*t)+G.D*v)) := by
      linear_combination -(x^2*L G t*r + x*(G.C+G.D*t)*r^2)*(g_mul p) + G.D*r^2*hv
    _ = _ := by rw [hq]; ring

theorem step_iff (G : Cubic ℤ) (hM : 0 < M) (hm : (p:ℤ) ∣ M)
    (hf : g p * M ∣ F G t) (z : ℤ) :
    g p * M * p ∣ F G (t+M*z) ↔
      (p:ℤ) ∣ F G t / (g p*M) + slope G p t * z := by
  obtain ⟨w,hw⟩ := divided G 1 t (hm.mul_right z)
  have eq : F G (t+M*z) = g p*M *
      (F G t / (g p*M) + slope G p t*z + p*(z*w)) := by
    simp only [one_mul,one_pow] at hw
    change F G (t+M*z) = _ at hw
    linear_combination hw - Int.mul_ediv_cancel' hf
  rw [eq,mul_dvd_mul_iff_left (mul_pos (g_pos p) hM).ne',dvd_add_left (dvd_mul_right _ _)]

/-- Exact necessary and sufficient congruence inside one initial direction. -/
theorem line_iff (hp : p.Prime) (hx : ¬ (p:ℤ) ∣ x)
    (hdir : (p:ℤ) ∣ y-x*t) (hv : IsCoprime (p:ℤ) (slope G p t))
    (hf : g p * (p:ℤ)^k ∣ F G t) :
    g p * (p:ℤ)^k ∣ G.eval x y ↔ (p:ℤ)^k ∣ y-x*t := by
  obtain ⟨w,hw⟩ := divided G x t hdir
  rw [show x*t+(y-x*t) = y by ring] at hw
  have hu : IsCoprime ((p:ℤ)^k) (x^2 * slope G p t + p*w) :=
    (((cop hp hx).pow_right.mul_right hv).add_mul_left_right w).pow_left
  rw [hw,dvd_add_right (hf.mul_left _),mul_assoc (g p),
    mul_dvd_mul_iff_left (g_pos p).ne',hu.dvd_mul_right_iff]

end SFC3.Lift
