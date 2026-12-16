import DyadicAll
import GoodUse
import ThirdChart

/-! At every prime, the original square, cube and power determine
all the tests for the 24-point projection. The only spectral inputs
here are columns for the available local directions and weights. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Jet.View
open Fibre Fibre.Test Gain Refined
variable {K E : Type} [Field K] [Field E] [CharZero K] {t : ℤ}
    {C a b c n q : ℕ} {G : Quad → ℝ}

theorem at_three (u : View K E 3 t C) (hb : 0<b) (hc : 0<C) (ha : 0<a)
    (ht : t.natAbs=b^3) (heq : ((C:ℤ)-t).natAbs=a^2) (hC : C.factorization 3=0)
    (pairs : Paired u.X) (cols : u.readings (b^3) G) :
    Measured (b^3) C 3 G u.adjust := by
  have s : Scale u.v 0 1 := normal_at u.normal
  have r := rational_law u.j u.normal Nat.prime_three
  let m : ℝ := (b^3).factorization 3
  have hj := ratio_val u.normal (pow_pos hb 3) hc ht
  rw [hC,Nat.cast_zero,sub_zero] at hj
  have hl := signed_quot u.j u.normal Nat.prime_three hc hC hb ht
  have hl' : Log u.j (((t:ℚ)/C:ℚ):K) 0 := by
    rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast];exact hl
  have hx := signed_quot_value u.normal hc hC ha heq
  rw [← ratio_sub K hc t,Nat.cast_ofNat] at hx
  have hh : (a.factorization 3:ℝ)=0 ∨ 1≤(a.factorization 3:ℝ) := by
    exact_mod_cast (by omega : a.factorization 3=0 ∨ 1≤a.factorization 3)
  have he : Log u.j (1-(((t:ℚ)/C:ℚ):K)) (-1) := by
    rw [← Rat.cast_one,← Rat.cast_sub] at hx ⊢
    exact ratio_log r hx
  have hr := (reg_one u.j le_rfl).sub (reg_ratio u.j u.normal hc hC t) le_rfl
  have H (i k) : ThreeBlock u.j u.z u.w (u.X i k) m :=
    three_block s r u.pair (u.roots.six_fibre i k) hj hl' hx hh he hr
  rcases order_ge (k:=3) le_rfl b 3 with h|h
  · apply u.odd_zero Nat.prime_three (by decide) h hC cols
    have hm : m=0 := by simp only [m,h,Nat.cast_zero]
    intro i k
    rcases H i k with h₁|h₁
    · exact (h₁.2 hm).relax (by norm_num)
    exact h₁.2.relax (by norm_num)
  apply u.odd_positive Nat.prime_three (by decide) (pow_pos hb _) hc ht hC h pairs cols
  · intro i
    have h₁ := (H i (false,0)).imp And.left And.left
    rw [u.roots.six] at h₁
    exact h₁
  intro i k hi
  rcases H i k with h₁|h₁
  · have hh' := h₁.1
    rw [u.roots.six] at hh'
    have hu : 3≤m := by unfold m;exact_mod_cast h
    have := hh'.unique hi
    linarith
  exact h₁.2

theorem measured (u : View K E q t (c^n)) (hq : q.Prime) (hn : 13≤n)
    (hp : Primitive (a^2) (b^3) (c^n)) (ht : t.natAbs=b^3)
    (heq : (((c^n:ℕ):ℤ)-t).natAbs=a^2)
    (pairs : Paired u.X) (cols : u.readings (b^3) G) :
    Measured (b^3) (c^n) q G u.adjust := by
  have ha : 0<a := Nat.pos_of_ne_zero (fun he => by have h := hp.1;simp [he] at h)
  have hb : 0<b := Nat.pos_of_ne_zero (fun he => by have h := hp.2.1;simp [he] at h)
  apply select (a:=u) hq hn hp ht (fun _ => ⟨u.adjust_pos,u.zero_readings hq cols⟩)
  intro hC
  by_cases h₂ : q=2
  · subst q;exact u.dyadic hp.2.1 hp.2.2.1 ha ht heq hC pairs cols
  by_cases h₃ : q=3
  · subst q;exact u.at_three hb hp.2.2.1 ha ht heq hC pairs cols
  exact u.good hq h₂ h₃ hp.2.1 hp.2.2.1 ha ht heq hC (order_ge le_rfl b q) pairs cols

end FC.Jet.View
#print axioms FC.Jet.View.at_three
#print axioms FC.Jet.View.measured
