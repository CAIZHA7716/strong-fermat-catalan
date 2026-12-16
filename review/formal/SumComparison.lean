import SumOrders
import Refined23

/-! Arithmetic downstream of the eighth-degree and Gaussian geometries.
Averaging the conjugate Gaussian factors at the places over q gives
v_q(y^5)/2 for each one. No unique factorization of Gaussian integers
is used to pass from this input to the bound on the rational integer y.
-/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FC.Sums
open Gain Real Refined Mark

def all8 (B C : ℕ) := ∀ U, Fiber8 U B C → ¬ Rational8 U
def start8 := avg (axis (7/2) (5/2) 1.936) (Gain.slope (7/2) (5/2) 1.628)
def inc8 := avg (axis (1/2) (1/2) 0.289) (Gain.slope (1/2) (1/2) 0.243)

def lower8 (q b c : ℕ) : ℝ :=
  if q=2 then
    let h : ℝ := if c=0 then 3/2 else 1
    1/4 - (max 0 (3*h-2)+h)/8
  else if b=0 then 0 else start8+((b:ℝ)-7)*inc8

def amount8 (B C : ℕ) :=
  lg B/8 + 3/4*log 2 + log (1+√((C:ℝ)/B))/4 + Fees.fee Fees.F3

def Source8 := ∀ (x z y n : ℕ), 7≤n → Primitive (x^2) (z^4) (y^n) →
  x^2+z^4=y^n → (¬2∣y^n) → all8 (y^n) (z^4) →
  Nonempty (Estimate (y^n) (z^4) lower8 (amount8 (y^n) (z^4)))

theorem upper8 {B C : ℕ} (h : C<B) :
    amount8 B C ≤ lg B/8 + log 2 - 0.42605 := by
  have hb : (0:ℝ)<B := by exact_mod_cast (show 0<B by omega)
  have h1 : (C:ℝ)/B ≤ 1 := (div_le_one hb).mpr (by exact_mod_cast h.le)
  have h2 : √((C:ℝ)/B) ≤ 1 := by simpa using sqrt_le_sqrt h1
  have h3 := log_le_log (by positivity : (0:ℝ) < 1+√((C:ℝ)/B))
    (show 1+√((C:ℝ)/B) ≤ 2 by linarith only [h2])
  unfold amount8
  linarith only [Fees.costF3,h3]

theorem local8 {q b c : ℕ} (hb : b=0 ∨ 7≤b) (ho : q=2 → b=0) :
    0.13194 * b ≤ lower8 q b c + (if q=2 then 1/4 else 0) := by
  by_cases h : q=2
  · subst q
    rw [ho rfl]
    by_cases hc : c=0 <;> norm_num [lower8,hc]
  rcases hb with rfl|hb
  · norm_num [lower8,h]
  have h7 : (7:ℝ) ≤ b := by exact_mod_cast hb
  have h0 : 0.92365<start8 := checkEight
  have hi : 0.14856 < inc8 := checkEightInc
  simp only [lower8,h,ite_false,show b≠0 by omega,add_zero]
  nlinarith only [h0,h7,mul_nonneg (sub_nonneg.mpr h7) (sub_nonneg.mpr hi.le)]

theorem read8 (src : Source8) (x z y n : ℕ) (hn : 7≤n)
    (hp : Primitive (x^2) (z^4) (y^n)) (he : x^2+z^4=y^n) :
    Nonempty (Ledger (y^n) (z^4) 1 0.13194 0 (1/4) 0
      (ht (x^2) (z^4) (y^n)/8 + log 2 - 0.42605)) := by
  have ho := four_orders hn hp he
  have h1 := hp.1
  have hh : z^4<y^n := by omega
  obtain ⟨s⟩ := src _ _ _ _ hn hp he ho (fun _ => nonrat8 hh)
  refine ⟨⟨s.S,s.supportB,s.supportC,s.two,s.three,s.gain,?_,?_⟩⟩
  · unfold ht
    rw [show mx (x^2) (z^4) (y^n)=y^n by unfold mx; omega]
    exact s.globalBound.trans (upper8 hh)
  · intro q hq
    have hh := local8 (q:=q) (c:=(z^4).factorization q) (order_ge hn y q)
      (fun e => by subst q;exact Nat.factorization_eq_zero_of_not_dvd ho)
    simp only [ite_self,add_zero]
    linarith only [s.clusters q hq,hh]

def allG (x z : ℕ) := ∀ (ζ U r : ℂ), standard ζ → GaussFiber x z r →
    U^3*(1-r)=1+r → ¬RationalPoint ζ U

def shortG := value (short d5 (1/2) (3/10) 0.21)
def longG := value (long d5 (1/2) (3/10) 0.16)
def coeffG := (0.13092+0.05329:ℝ)/2

def lowerG (q b c : ℕ) : ℝ :=
  if q=2 then
    let h : ℝ := if c=0 then 1 else 1/3
    let e : ℝ := if c=0 then 1/6 else 1/3
    e-5/13*h+5/13*min h (1/2)
  else if q=3 then -5/13*(1/2)+4/13*min (1/2) (1/3)
  else (shortG+longG)/2*b

def amountG (B : ℕ) (u v : ℝ) := lg B/12 + log 3/4 + log (u+v)/2 + Fees.fee Fees.D

def SourceG := ∀ (x y z : ℕ), Primitive (x^2) (y^5) (z^6) → x^2+z^6=y^5 →
  (¬2∣y^5) → (¬3∣y^5) → allG x z →
  ∃ u v : ℝ, 0<u ∧ 0<v ∧ u^3+v^3=4 ∧
    Nonempty (Estimate (y^5) (z^6) lowerG (amountG (y^5) u v))

theorem upperG {u v : ℝ} (hu : 0<u) (hv : 0<v) (he : u^3+v^3=4) :
    log (u+v)/2 ≤ (2/3)*log 2 := by
  have h : (u+v)^3 ≤ 2^4 := by
    nlinarith only [he,mul_nonneg (add_pos hu hv).le (sq_nonneg (u-v))]
  have h1 := log_le_log (by positivity) h
  rw [log_pow,log_pow] at h1
  norm_num only [Nat.cast_ofNat] at h1
  linarith only [h1]

theorem localG {q b c : ℕ} (h2 : q=2 → b=0) (h3 : q=3 → b=0) :
    coeffG * b ≤ lowerG q b c + (if q=2 then 1/39 else 0) + (if q=3 then 7/78 else 0) := by
  by_cases h : q=2
  · subst q;rw [h2 rfl];by_cases hc : c=0 <;> norm_num [lowerG,hc]
  by_cases h' : q=3
  · subst q;rw [h3 rfl];norm_num [lowerG]
  simp only [lowerG,h,h',ite_false,add_zero]
  have hs : 0.13092 < shortG := checkGaussianS
  have hl : 0.05329 < longG := checkGaussianL
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold coeffG
  linarith only [hs,hl]

theorem readG (src : SourceG) (x y z : ℕ) (hp : Primitive (x^2) (y^5) (z^6))
    (he : x^2+z^6=y^5) :
    (0.13092+0.05329-1/6)*(lg (y^5)/2) ≤
      (1/4+7/78)*log 3 + (2/3+1/39)*log 2 - 0.256040 := by
  obtain ⟨h2,h3⟩ := six_orders hp he
  obtain ⟨hx,hz⟩ := bases (by decide) hp.1 hp.2.2.1
  obtain ⟨u,v,hu,hv,huv,⟨s⟩⟩ := src _ _ _ hp he h2 h3 (fun _ _ _ => nonratG hx hz)
  have d : Ledger (y^5) (z^6) 1 coeffG 0 (1/39) (7/78) (amountG (y^5) u v) := by
    refine ⟨s.S,s.supportB,s.supportC,s.two,s.three,s.gain,s.globalBound,?_⟩
    intro q hq
    have h := localG (q:=q) (b:=(y^5).factorization q) (c:=(z^6).factorization q)
      (fun e => by subst q;exact Nat.factorization_eq_zero_of_not_dvd h2)
      (fun e => by subst q;exact Nat.factorization_eq_zero_of_not_dvd h3)
    simp only [ite_self,add_zero]
    linarith only [h,s.clusters q hq]
  have h := d.combine (by decide)
  unfold amountG coeffG at h
  linarith only [h,upperG hu hv huv,Fees.costD]

end FC.Sums
#print axioms FC.Sums.read8
#print axioms FC.Sums.readG
