import OddJet
import Orient24

/-! Active blocks at 3 and away from 6 are selected in the same
way. Only the charge for an inactive block depends on the prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Jet.View
open Fibre Fibre.Test Gain
variable {K E : Type} [Field K] [Field E] [CharZero K]
    {B C x q : ℕ} {t : ℤ} (a : View K E q t C) {G : Quad → ℝ}

theorem odd_positive (hq : q.Prime) (h₂ : q≠2)
    (hb : 0<B) (hc : 0<C) (ht : t.natAbs=B) (hC : C.factorization q=0)
    (hm : 3≤B.factorization q)
    (pairs : Paired a.X) (cols : a.readings B G)
    (orders : ∀ i, Eqv a.v (a.W i-1) (B.factorization q:ℝ) ∨ Eqv a.v (a.W i-1) 0)
    (other : ∀ i k, Eqv a.v (a.W i-1) 0 →
      InChart a.j a.z a.w (a.X i k) (if q=3 then 7/6 else 0)) :
    Measured B C q G a.adjust := by
  have s := normal_at a.normal
  unfold At at s
  rw [ite_eq_right h₂] at s
  let m : ℝ := B.factorization q
  have hm' : 3≤m := by unfold m;exact_mod_cast hm
  have hj := ratio_val a.normal hb hc ht
  rw [hC,Nat.cast_zero,sub_zero] at hj
  have r := rational_law a.j a.normal hq
  obtain ⟨σ,hσ⟩ := a.roots.group_one s hj (r:=m) (u:=0) (by unfold m;ring) orders
  have h (i : Fin 4) (hi : i=0) : Eqv a.v (a.W (σ i)-1) (m+0) ∧ 0<m ∧
      Log a.j (a.W (σ i)-1) (-1) := by
    have hv := hσ i
    rw [ite_eq_left hi] at hv
    exact ⟨hv.shift (by ring),by linarith,
      deep_gap s r (a.roots.fibre _) hj (ratio_log r hj) hv (by linarith)⟩
  obtain ⟨τ,hτ⟩ := a.roots.orient pairs s r σ (fun i => i=0) (fun _ => m) h
  refine ⟨τ,fun i => ?_⟩
  have hn : B.factorization q≠0 := by omega
  rw [t24,ite_eq_right h₂]
  by_cases hi : i.1=0
  · obtain ⟨hx,hl⟩ := (hτ i).2 hi
    by_cases h₃ : q=3
    · subst q
      rw [ite_eq_left rfl,data3,ite_eq_right hn,ite_eq_left hi]
      have he : (if i.2.1 then 0 else 1/2) ≤ a.adjust (τ i) := by
        split
        · exact a.adjust_pos _
        · next h' =>
            have hh : i.2.1=false := by exact Bool.eq_false_iff.mpr h'
            rw [hh] at hx
            unfold adjust
            rw [a.pair.canonical.2]
            exact short_extra (normal_at a.normal) a.pair.canonical.1 (by linarith : 2≤m) hx
      exact (cols _).three hq he hm'
        (flag_three a.j a.normal a.pair.canonical.1 (by linarith : 2≤m) hx hl)
    rw [ite_eq_right h₃,data0,ite_eq_right hn,ite_eq_left hi]
    have hy := flag_other a.j a.normal h₃ a.pair.canonical.1 (by linarith : 1≤m) hx hl
    apply (cols _).regular hq (a.adjust_pos _) (by change 0≤m-3;linarith) (Or.inr rfl)
    rw [show 3+((B.factorization q:ℝ)-3)=m by unfold m;ring]
    exact hy
  have hd := hσ i.1
  rw [ite_eq_right hi,← (hτ i).1] at hd
  have hy := (other _ (τ i).2 hd).read (a.zero_readings hq cols _)
    (by split <;> norm_num) (a.adjust_pos (τ i))
  by_cases h₃ : q=3
  · subst q
    rw [ite_eq_left rfl,data3,ite_eq_right hn,ite_eq_right hi]
    exact hy
  rw [ite_eq_right h₃,data0,ite_eq_right hn,ite_eq_right hi]
  rw [ite_eq_right h₃] at hy
  exact hy

theorem odd_zero (hq : q.Prime) (h₂ : q≠2) (hB : B.factorization q=0)
    (hC : C.factorization q=0) (cols : a.readings B G)
    (all : ∀ i k, InChart a.j a.z a.w (a.X i k) (if q=3 then 5/4 else 0)) :
    Measured B C q G a.adjust := by
  refine ⟨Equiv.refl _,fun i => ?_⟩
  have hy := (all i.1 i.2).read (a.zero_readings hq cols i) (by split <;> norm_num) (a.adjust_pos i)
  rw [hB,hC,t24,ite_eq_right h₂]
  by_cases h₃ : q=3
  · subst q;exact hy
  rw [ite_eq_right h₃] at hy ⊢
  exact hy

end FC.Jet.View
#print axioms FC.Jet.View.odd_positive
#print axioms FC.Jet.View.odd_zero
