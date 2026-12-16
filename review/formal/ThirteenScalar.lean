import ThirteenBounds
import ThirteenGain

/-! Averages before division by the number of marks. Each of the
four blocks has six roots, paired by the two flag types. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace FC.Thirteen
open Gain Fibre Jet

def regPay (t : ℝ) := regularRow.read stepRow u t
def twoPay := dyadicRow.read stepRow u 0
def triPay (t : ℝ) := triRow.read stepRow u t (1/2)
def idle (q : ℕ) (d : ℝ) := if q=3 then -(0.245+α*(d-1)) else -α*d
def big (q n : ℕ) := idle q (bigCost q n)
def little (q n : ℕ) := idle q (littleCost q n)
def oddActive (q : ℕ) (t : ℝ) := if q=3 then triPay t else regPay t
def oddIdle (q : ℕ) := idle q (if q=3 then 7/6 else 0)

theorem regular_le {t : ℝ} (ht : 0≤t) :
    regular+t*increment ≤ blend (regPay t) :=
  Duo.regular (a:=regularRow) (b:=stepRow) (P:=u)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [Admissible,u]) (by decide +kernel) ht

theorem dyadic_le : dyadic ≤ blend twoPay := by
  have hh : dyadic+0*increment ≤ blend twoPay :=
    Duo.regular (a:=dyadicRow) (b:=stepRow) (P:=u)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by norm_num [Admissible,u]) (by decide +kernel) (by norm_num)
  simpa using hh

theorem tri_le {t : ℝ} (ht : 0≤t) :
    tri+t*increment ≤ blend (triPay t) :=
  Duo.ramified (a:=triRow) (b:=stepRow) (P:=u)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [Admissible,u]) (by decide +kernel) ht

theorem odd_le {q m : ℕ} (h₂ : q≠2) (hm : 3≤m) :
    required q m 0 ≤ (blend (oddActive q (m-3:ℝ))+3*blend (flat (oddIdle q)))/4 := by
  have ht : 0≤(m:ℝ)-3 := sub_nonneg.mpr (by exact_mod_cast hm)
  have hi := mul_le_mul_of_nonneg_left inc_lb.le ht
  rw [blend_flat]
  by_cases h₃ : q=3
  · norm_num [required,oddActive,oddIdle,idle,h₃,ratio.1]
    linarith only [ht,hi,tri_le ht,tri_lb]
  norm_num [required,oddActive,oddIdle,idle,h₂,h₃]
  linarith only [ht,hi,regular_le ht,regular_lb]

theorem two_six_le : required 2 6 0 ≤ (blend twoPay+3*blend twoPay)/4 := by
  norm_num [required]
  linarith only [dyadic_le,dyadic_lb]

theorem two_high_le {m : ℕ} (hm : 7≤m) :
    required 2 m 0 ≤ (blend (regPay (m-7:ℝ))+3*blend twoPay)/4 := by
  have ht : 0≤(m:ℝ)-7 := sub_nonneg.mpr (by exact_mod_cast hm)
  have hi := mul_le_mul_of_nonneg_left inc_lb.le ht
  norm_num [required]
  linarith only [ht,hi,regular_le ht,regular_lb,dyadic_le,dyadic_lb]

theorem pole_le {q n : ℕ} (h₂ : q≠2) (hn : n=13 ∨ 26≤n) :
    required q 0 n ≤ (blend (flat (big q n))+3*blend (flat (little q n)))/4 := by
  rw [blend_flat,blend_flat]
  rcases hn with rfl|hn
  · by_cases h₃ : q=3 <;>
      norm_num [required,big,little,bigCost,littleCost,idle,h₂,h₃,ratio.1,ratio.2.1]
  have hm : (26:ℝ)≤n := by exact_mod_cast hn
  by_cases h₃ : q=3
  · have h : max (1/2) (3-1/2-(1/3+(n:ℝ)/18)) ≤ 13/18 :=
      max_le (by norm_num) (by linarith)
    norm_num [required,big,little,bigCost,littleCost,idle,h₃,ratio.1,show n≠13 by omega]
    linarith only [h]
  norm_num [required,big,little,bigCost,littleCost,idle,h₂,h₃,show n≠13 by omega,
    max_eq_left (by linarith : 1-(n:ℝ)/18≤0)]

variable {a b : Pay} {g e : Quad → ℝ} {r : ℝ}

theorem permute (σ : Equiv.Perm Quad)
    (h : r ≤ (blend a+3*blend b)/4)
    (step : ∀ i, quadPay a b i ≤ g (σ i)+e (σ i)) :
    24*r ≤ ∑ i,(g i+e i) := by
  have hl := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => step i)
  rw [sum_quad,show (Fintype.card Quad:ℝ)=24 by simp [Quad,PairIdx],
    show (∑ i, (g (σ i)+e (σ i)))=∑ i, (g i+e i) from Equiv.sum_comp σ (fun i => g i+e i)] at hl
  linarith only [h,hl]

theorem constant (h : ∀ i, r≤g i+e i) :
    24*r ≤ ∑ i,(g i+e i) := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show (Fintype.card Quad:ℝ)=24 by simp [Quad,PairIdx]] using hh

end FC.Thirteen
#print axioms FC.Thirteen.pole_le
#print axioms FC.Thirteen.odd_le
#print axioms FC.Thirteen.two_high_le
