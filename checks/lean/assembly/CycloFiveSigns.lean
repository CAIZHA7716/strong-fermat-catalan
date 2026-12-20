import CycloFiveLift
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.IntervalCases

/-! For a 5-adically normalized point on either curve the reduced
abscissa is a rational square. The only possible negative class on the
first curve is excluded by the exact list of squares modulo 32. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000
namespace FC.CycloFive
open Mordell
variable {x : ℚ} {a p q : ℤ}

def square32 (n : ℤ) := n%32=0 ∨ n%32=1 ∨ n%32=4 ∨ n%32=9 ∨ n%32=16 ∨ n%32=17 ∨ n%32=25
instance (n : ℤ) : Decidable (square32 n) := by unfold square32;infer_instance

theorem in32 (t : ℤ) : square32 (t^2) := by
  have ht : t^2%32=(t%32)^2%32 := by rw [sq,sq,Int.mul_emod t t]
  unfold square32
  rw [ht]
  have h : 0≤t%32 ∧ t%32<32 := by omega
  obtain ⟨h₁,h₂⟩ := h
  generalize he : t%32=r at h₁ h₂ ⊢
  interval_cases r <;> decide

def pair32 (p q : ℤ) := square32 (-(p*q)) → square32 (-(quad 50 125 p q)) →
    2∣p ∧ 2∣q
instance (p q : ℤ) : Decidable (pair32 p q) := by unfold pair32;infer_instance

theorem small : ∀ i j : Fin 32, pair32 (i.val:ℤ) (j.val:ℤ) := by decide +kernel

theorem check32 (p q : ℤ) : pair32 p q := by
  let i : Fin 32 := ⟨(p%32).toNat,by omega⟩
  let j : Fin 32 := ⟨(q%32).toNat,by omega⟩
  have hp : (i.val:ℤ)=p%32 := by unfold i;simp;omega
  have hq : (j.val:ℤ)=q%32 := by unfold j;simp;omega
  have h := small i j
  rw [hp,hq] at h
  have ha : p ≡ p%32 [ZMOD 32] := by unfold Int.ModEq;simp
  have hb : q ≡ q%32 [ZMOD 32] := by unfold Int.ModEq;simp
  have hc : quad 50 125 p q ≡ quad 50 125 (p%32) (q%32) [ZMOD 32] :=
    ((ha.pow 2).add (((Int.ModEq.refl 50).mul ha).mul hb)).add
      ((Int.ModEq.refl 125).mul (hb.pow 2))
  unfold pair32 square32 at h ⊢
  rw [show -(p*q)%32= -((p%32)*(q%32))%32 from (ha.mul hb).neg,
      show -(quad 50 125 p q)%32= -(quad 50 125 (p%32) (q%32))%32 from hc.neg]
  intro h₁ h₂
  have := h h₁ h₂
  omega

theorem minus_impossible (ha : a=50 ∨ a= -25) (hc : IsCoprime p q) {r t : ℤ}
    (h₁ : p*q= -(r^2)) (h₂ : -(quad a 125 p q)=t^2) : False := by
  rcases ha with rfl|rfl
  · obtain ⟨hp,hq⟩ := check32 p q (by rw [h₁,neg_neg];exact in32 _)
      (by rw [h₂];exact in32 _)
    obtain ⟨u,v,h⟩ := hc
    have hd := dvd_add (dvd_mul_of_dvd_right hp u) (dvd_mul_of_dvd_right hq v)
    rw [h] at hd
    omega
  unfold quad at h₂
  have : 0 < p^2+ -25*p*q+125*q^2 := by
    have nz : p≠0 ∨ q≠0 := by
      by_contra! h
      obtain ⟨u,v,hv⟩ := hc
      simp [h] at hv
    rcases nz with h|h <;> nlinarith only [sq_pos_of_ne_zero h,sq_nonneg p,sq_nonneg q,sq_nonneg r,h₁]
  nlinarith only [this,h₂,sq_nonneg t]

theorem free.square (hx : free x) (ha : a=50 ∨ a= -25) (h : curve a 125 x) :
    ∃ r : ℚ, x=r^2 := by
  obtain ⟨w,hw⟩ := cleared h
  have hc := reduced x
  obtain ⟨r,hr|hr⟩ := Int.sq_of_isCoprime (cop_quad a hc hx) hw
  · have hh : (x.num:ℚ)*x.den=(r:ℚ)^2 := by exact_mod_cast hr
    refine ⟨r/x.den,?_⟩
    have hd : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
    rw [div_pow,←hh,←coord x]
    field_simp
  have hn : r≠0 := by
    intro hz
    rw [hz] at hr
    have h0 := mul_ne_zero (Rat.num_ne_zero.mpr hx.nz) (Int.ofNat_ne_zero.mpr x.den_ne_zero)
    exact h0 (by simpa using hr)
  have hsq : IsSquare (-(quad a 125 x.num x.den)) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨(w:ℚ)/r,?_⟩
    rw [Int.cast_neg,←sq,div_pow,eq_div_iff (by exact_mod_cast pow_ne_zero 2 hn)]
    have he : ((-(r^2):ℤ):ℚ)*((quad a 125 x.num x.den:ℤ):ℚ)=(w:ℚ)^2 := by
      rw [hr] at hw
      exact_mod_cast hw
    push_cast at he
    linarith only [he]
  obtain ⟨t,ht⟩ := hsq
  exact (minus_impossible ha hc hr (by rw [sq];exact ht : -(quad a 125 x.num x.den)=t^2)).elim

end FC.CycloFive
#print axioms FC.CycloFive.free.square
