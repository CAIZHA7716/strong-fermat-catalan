import Uniform24Local

/-! Spread the worst pole loss over the whole denominator. This gives a
single coefficient even when nonzero prime orders vary from prime to prime. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section
namespace FC.Thirteen.Dual.Uniform
open Jet Fibre Refined Real

variable {K : Type} [Field K] [CharZero K] {a b c N n : ℕ} {t : ℤ}

variable {E : Type} [Field E] {q B : ℕ} {G : Quad → ℝ}

def need (q b m : ℕ) := required q b 0 - ρ*m

theorem poles_rate (h₂ : q≠2) (hn : 13≤n) :
    need q 0 n ≤ (blend (flat (big q n))+3*blend (flat (little q n)))/4 := by
  rw [blend_flat,blend_flat]
  have hm : (13:ℝ)≤n := by exact_mod_cast hn
  by_cases h₃ : q=3
  · have h : max (1/2) (3-1/2-(1/3+(n:ℝ)/18)) ≤ 13/9 :=
      max_le (by norm_num) (by linarith)
    norm_num [need,required,big,little,bigCost,littleCost,idle,h₃,ratio.1,ratio.2.2]
    linarith only [h,hm]
  have h : max 0 (1-(n:ℝ)/18)≤5/18 := max_le (by norm_num) (by linarith)
  norm_num [need,required,big,little,bigCost,littleCost,idle,h₂,h₃,ratio.1,ratio.2.2]
  linarith only [h,hm]

theorem poles (deep : Deep N) (r : Rules) {B : ℕ} {t : ℤ} (a : View K E q t (N))
    {G : Quad → ℝ} (hq : q.Prime) (h₂ : q≠2)
    (hb : 0<B) (hc : 0<N) (ht : t.natAbs=B) (h : B.gcd (N)=1)
    (hm : (N).factorization q≠0) (cols : Inputs a B G) :
    24 * need q (B.factorization q) (N.factorization q) ≤ ∑ i,(G i+a.adjust i) := by
  have hB := other_zero hq h hm
  have h₁ := (deep q).resolve_left hm
  have hu := ratio_val a.normal hb hc ht
  rw [hB,Nat.cast_zero,zero_sub] at hu
  have s := normal_at a.normal
  have hr := rational_law a.j a.normal hq
  have hn : 13≤((N).factorization q:ℝ) := by
    exact_mod_cast (by omega : 13≤(N).factorization q)
  obtain ⟨σ,hσ⟩ := group_poles s hr hn hu a.roots
  let τ : Equiv.Perm Quad := Equiv.prodCongr σ (Equiv.refl _)
  rw [hB]
  apply permute τ (poles_rate h₂ h₁)
  intro i
  have h₀ := hσ i.1 i.2
  unfold quadPay
  by_cases hi : i.1=0
  · rw [ite_eq_left hi] at h₀ ⊢
    exact (cols (τ i)).big r hq h₂ a.pair (a.adjust_pos _) s hr hn h₀
  rw [ite_eq_right hi] at h₀ ⊢
  exact (cols (τ i)).little r hq h₂ a.pair (a.adjust_pos _) s hr hn h₀


theorem decrease (q b m : ℕ) : need q b m ≤ required q b m := by
  by_cases h : m=13
  · subst m
    norm_num [need,required,ρ]
    linarith
  have hn := mul_nonneg supported_scale.2.2.le (Nat.cast_nonneg (α:=ℝ) m)
  simp only [need,required,h,ite_false]
  norm_num
  linarith only [hn]

theorem local_all (deep : Deep N) (v : View K E q t N)
    (hq : q.Prime) (hp : Primitive (a^2) (b^3) N)
    (ht : t.natAbs=b^3) (he : ((N:ℤ)-t).natAbs=a^2) (pairs : Paired v.X)
    (cols : Inputs v (b^3) G) :
    24*need q ((b^3).factorization q) (N.factorization q) ≤
      ∑ i, (G i + (v.adjust i + rebate q N)) := by
  have ha : 0<a := Nat.pos_of_ne_zero (fun e => by have hh := hp.1;simp [e] at hh)
  have hb : 0<b := Nat.pos_of_ne_zero (fun e => by have hh := hp.2.1;simp [e] at hh)
  by_cases h₂ : q=2
  · subst q
    apply (mul_le_mul_of_nonneg_left (decrease _ _ _) (by norm_num : (0:ℝ)≤24)).trans
    rcases deep 2 with hC|hC
    · simpa only [Charge,rebate,Mahler.credit,hC,ite_true,add_zero] using
        at_two v jointRules hp.2.1 hp.2.2.1 ha ht he hC pairs cols
    exact dyadic_pole v hp.2.1 hp.2.2.1 ht hp.2.2.2.2.2.1 hC cols
  simp only [rebate,h₂,ite_false,add_zero]
  by_cases hC : N.factorization q=0
  · apply (mul_le_mul_of_nonneg_left (decrease _ _ _) (by norm_num : (0:ℝ)≤24)).trans
    by_cases h₃ : q=3
    · subst q
      exact at_three jointRules v hb hp.2.2.1 ha ht he hC pairs cols
    exact good jointRules v hq h₂ h₃ hp.2.1 hp.2.2.1 ha ht he hC (order_ge le_rfl b q) pairs cols
  exact poles deep jointRules v hq h₂ hp.2.1 hp.2.2.1 ht hp.2.2.2.2.2.1 hC cols

end FC.Thirteen.Dual.Uniform
#print axioms FC.Thirteen.Dual.Uniform.local_all
