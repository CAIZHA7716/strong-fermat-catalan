import JetModel
import DyadicLowEnd

/-! Apply the two shallow cases to every mark of the original signed
square / cube / nth-power equation, without specifying a root order. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Jet.View
open Fibre Fibre.Test Gain

variable {K E : Type} [Field K] [Field E] [CharZero K]
    {B C x : ℕ} {t : ℤ} (a : View K E 2 t C) {g e : Quad → ℝ}

theorem dyadic00 (hb : 0<B) (hc : 0<C) (hx : 0<x)
    (ht : t.natAbs=B) (heq : ((C:ℤ)-t).natAbs=x^2)
    (hB : B.factorization 2=0) (hC : C.factorization 2=0)
    (he : ∀ i, 0≤e i) (hz : a.readZero g) : Measured B C 2 g e := by
  have s : Scale a.v 1 0 := normal_at a.normal
  have r := rational_law a.j a.normal Nat.prime_two
  have hj := ratio_val a.normal hb hc ht
  rw [hB,hC,Nat.cast_zero,sub_zero] at hj
  have ha := signed_quot_value a.normal hc hC hx heq
  rw [← ratio_sub K hc t,Nat.cast_ofNat] at ha
  have hl := signed_quot a.j a.normal Nat.prime_two hc hC hx heq
  rw [← ratio_sub K hc t] at hl
  have hm : 1≤(x.factorization 2:ℝ) := by exact_mod_cast odd_difference hb hc hB hC ht hx heq
  refine ⟨Equiv.refl _,fun i => ?_⟩
  have hf := a.roots.six_fibre i.1 i.2
  have hd := dyadic_zero s r hf hj ha hm hl
  have hu := ((fibre_unit s hf hj le_rfl).unit_root (by decide)).ge
  have hy := chart_unit s a.pair hu hd (by norm_num)
  change InChart a.j a.z a.w (a.X i.1 i.2) 1 at hy
  rw [hB,hC]
  exact hy.read (hz i) (by norm_num) (he i)

theorem dyadic30 (hb : 0<B) (hc : 0<C) (ht : t.natAbs=B)
    (hB : B.factorization 2=3) (hC : C.factorization 2=0)
    (he : ∀ i, 0≤e i) (hz : a.readZero g) : Measured B C 2 g e := by
  have s : Scale a.v 1 0 := normal_at a.normal
  have r := rational_law a.j a.normal Nat.prime_two
  have hj := ratio_val a.normal hb hc ht
  rw [hB,hC,Nat.cast_zero,Nat.cast_ofNat,sub_zero] at hj
  have hn : (t:ℚ)/C≠0 := by intro h;apply hj.ne;rw [h,Rat.cast_zero]
  have hl := r _ hn
  refine ⟨Equiv.refl _,fun i => ?_⟩
  have hf := a.roots.six_fibre i.1 i.2
  have hd := dyadic_three s r hf hj hl
  have hu := ((fibre_unit s hf hj (by norm_num)).unit_root (by decide)).ge
  have hy := chart_unit s a.pair hu hd (by norm_num)
  change InChart a.j a.z a.w (a.X i.1 i.2) (1/2) at hy
  rw [hB,hC]
  exact hy.read (hz i) (by norm_num) (he i)

end FC.Jet.View
#print axioms FC.Jet.View.dyadic00
#print axioms FC.Jet.View.dyadic30
