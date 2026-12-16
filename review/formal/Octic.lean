import ModelBridge
import SumComparison

/-! The octic source for x²+z⁴=yⁿ. The archimedean expression follows
from the four-power equation by lifting to the model of degree twelve,
with the same negative parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.Octic
open Real Mark Gain Sums Refined

def arch (C : ℕ) (U : ℂ) :=
  lg C/8 + log 2/2 + log (‖U‖+‖U‖⁻¹)/2

theorem square {r B C : ℝ} (hr : 0<r) (hb : 0<B) (hc : 0<C)
    (he : C*(r^4+1)^2=4*B*r^4) :
    √(C/B)*(r+r⁻¹)^2=2*(1+√(C/B)) := by
  have h : (√(C/B)*(r^4+1))^2=(2*r^2)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,div_eq_iff hb.ne']
    linear_combination he
  have hh := (sq_eq_sq₀ (by positivity) (by positivity)).mp h
  field_simp
  linear_combination hh

theorem norm_eq {B C : ℕ} {U : ℂ} (hc : 0<C) (hb : C<B)
    (h : Fiber8 U B C) :
    0<‖U‖ ∧ (C:ℝ)*(‖U‖^4+1)^2=4*(B:ℝ)*‖U‖^4 := by
  have ht : U ≠ 0 := by intro he;subst U;norm_num [Fiber8] at h;omega
  have h' : (C:ℂ)*(U^4+1)^2= -((B:ℂ)-C)*(4*U^4) := by
    unfold Fiber8 at h
    linear_combination h
  have hp := parallelogram_law_with_norm ℂ (U^4) 1
  have hf := congrArg norm h
  have hg := congrArg norm h'
  rw [← Nat.cast_sub hb.le] at hg
  simp only [norm_mul,norm_neg,norm_pow,Complex.norm_natCast,Complex.norm_ofNat,norm_one] at hf hg hp
  rw [Nat.cast_sub hb.le] at hg
  refine ⟨norm_pos_iff.mpr ht,?_⟩
  linear_combination -(C:ℝ)/2*hp+hf/2+hg/2

theorem arch_eq {B C : ℕ} {U : ℂ} (hc : 0<C) (hb : C<B)
    (h : Fiber8 U B C) : arch C U + Fees.fee Fees.F3 = amount8 B C := by
  have hc' : 0<(C:ℝ) := by exact_mod_cast hc
  have hb' : 0<(B:ℝ) := by exact_mod_cast hc.trans hb
  obtain ⟨hr,he⟩ := norm_eq hc hb h
  have a := congrArg log (square hr hb' hc' he)
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by norm_num) (by positivity),
    log_sqrt (by positivity),log_div hc'.ne' hb'.ne'] at a
  norm_num only [Nat.cast_ofNat] at a
  unfold amount8 arch lg
  linarith only [a]

theorem exists8 {B C : ℕ} (hc : 0<C) : ∃ U, Fiber8 U B C := by
  have hc' : (C:ℂ)≠0 := by exact_mod_cast hc.ne'
  obtain ⟨V,hv⟩ := root12 (-(B:ℂ)/C)
  obtain ⟨U,hu⟩ := IsAlgClosed.exists_pow_nat_eq (V^6) (by decide : 0<4)
  refine ⟨U,?_⟩
  unfold Fiber8
  unfold fiber12 at hv
  rw [hu,hv]
  field_simp

def first : Duo := ⟨⟨7/2,5/2,1.936⟩,⟨7/2,5/2,1.628⟩⟩
def step : Duo := ⟨⟨1/2,1/2,0.289⟩,⟨1/2,1/2,0.243⟩⟩
def active (t : ℝ) := first.read step f3 t 0 1 (1/4)
def request (q b c : ℕ) : Pay :=
  if q=2 then flat (lower8 2 b c)
  else if b=0 then flat 0 else active ((b:ℝ)-7)

theorem active_le {t : ℝ} (ht : 0≤t) : start8+t*inc8 ≤ blend (active t) := by
  have h := Duo.bound (a:=first) (b:=step) (P:=f3) (f₀:=1) (f₁:=1/4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [Admissible,f3]) (by decide +kernel) (by norm_num) (by norm_num) ht 0
  simpa only [start8,inc8,axis,Gain.slope,first,step,avg,active,Duo.rate,Row.term,zero_add]
    using h

theorem request_le {q b c : ℕ} (hb : b=0 ∨ 7≤b) : lower8 q b c ≤ blend (request q b c) := by
  by_cases hh : q=2
  · subst q;simp [request]
  simp only [request,lower8,hh,ite_false]
  split
  · simp
  next hn => exact active_le (sub_nonneg.mpr (by exact_mod_cast hb.resolve_left hn))

def Source := ∀ (x z y n : ℕ), 7≤n → Primitive (x^2) (z^4) (y^n) → x^2+z^4=y^n →
  (¬2∣y^n) → all8 (y^n) (z^4) → ∀ U, Fiber8 U (y^n) (z^4) →
  Realized (y^n) (z^4) (arch (z^4) U) (Fees.fee Fees.F3)
    (fun q b c => pairPay 4 (request q b c))

theorem read (s : Source) : Source8 := by
  intro x z y n hn hp he ho hall
  have hc := hp.2.1
  have hb : z^4<y^n := by have := hp.1;omega
  obtain ⟨U,h⟩ := exists8 (B:=y^n) hc
  have h' := s x z y n hn hp he ho hall U h
  rw [← arch_eq hc hb h]
  refine assemble h' ?_
  intro q _
  rw [sum_pair]
  exact mul_le_mul_of_nonneg_left (request_le (order_ge hn y q)) (by positivity)

end FC.Fibre.Octic
#print axioms FC.Fibre.Octic.arch_eq
#print axioms FC.Fibre.Octic.read
