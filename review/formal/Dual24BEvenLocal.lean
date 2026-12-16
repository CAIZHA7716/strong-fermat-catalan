import ThirteenHeight

/-! At the dyadic poles of the B cover the zero-weight reading can
still use the joint (1,2,1) estimate at shift zero. The uniform
derivative loss 29/18 suffices on all 24 labels simultaneously.
Charge the Mahler content exactly once, through the adjustment. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Thirteen.Dual
open Jet Fibre Refined
variable {K E : Type} [Field K] [CharZero K] [Field E]
    {q a b B C c : ℕ} {t : ℤ} {G : Quad → ℝ}

def rebate (q C : ℕ) := if q=2 then Mahler.credit (C.factorization 2) else 0

def ChargePlus (v : View K E q t C) (B : ℕ) (G : Quad → ℝ) :=
  24*required q (B.factorization q) (C.factorization q) ≤
    ∑ i, (G i + (v.adjust i + rebate q C))

theorem dyadic_value :
    (-0.238:ℝ) ≤ amountTwo 0 (29/18)/(Gain.mass u:ℝ) := by
  norm_num [amountTwo,mass_u]

omit [CharZero K] in
theorem dyadic_read {ν : Val K} {j : Lift ν E} {z w x : K} {g : ℝ}
    (cols : Joint j 2 z w x (menu B) g) (hc : InChart j z w x (29/18)) :
    -0.238≤g := by
  obtain ⟨y,hy,hv,hd⟩ := hc
  have hh := (cols.neutral y hy hv).dyadic (c:=0) (by norm_num) (by simpa using hv)
    hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact dyadic_value.trans (by simpa only [Rat.cast_zero,zero_mul,sub_zero] using hh)

theorem dyadic_pole (v : View K E 2 t C) (hb : 0<B) (hc : 0<C) (ht : t.natAbs=B)
    (hg : B.gcd C=1) (hm : 13≤C.factorization 2) (cols : Inputs v B G) :
    ChargePlus v B G := by
  have hC : C.factorization 2≠0 := by omega
  have hB := other_zero Nat.prime_two hg hC
  have hu := ratio_val v.normal hb hc ht
  rw [hB,Nat.cast_zero,zero_sub] at hu
  have s := normal_at v.normal
  have r := rational_law v.j v.normal Nat.prime_two
  have hn : 13≤(C.factorization 2:ℝ) := by exact_mod_cast hm
  have h₁ : bigCost 2 (C.factorization 2) ≤ 29/18 := by
    norm_num [bigCost]
    linarith only [hn]
  have h₂ : littleCost 2 (C.factorization 2) ≤ 29/18 := by
    norm_num [littleCost]
    linarith only [hn]
  unfold ChargePlus
  apply constant
  intro i
  have h : InChart v.j v.z v.w (v.X i.1 i.2) (29/18) := by
    rcases Jet.pole s r hn hu (v.roots.six_fibre i.1 i.2) with hl|hb
    · exact (little_chart s r v.pair hn hl).down h₂
    exact (big_chart s r v.pair hn hb).down h₁
  have hd := dyadic_read (cols i) h
  have hk : 0≤(if C.factorization 2=13 then κ else 0) := by
    split
    · exact supported_scale.2.1.le
    exact le_rfl
  rw [hB]
  norm_num [required,rebate,Mahler.credit,hC]
  linarith only [hd,hk,v.adjust_pos i]

def LocalAll :=
  ∀ {K E : Type} [Field K] [CharZero K] [Field E] {q a b c : ℕ} {t : ℤ},
    ∀ (v : View K E q t (c^13)) {G : Quad → ℝ}, q.Prime →
    Primitive (a^2) (b^3) (c^13) →
    t.natAbs=b^3 → (((c^13:ℕ):ℤ)-t).natAbs=a^2 → Paired v.X →
    Inputs v (b^3) G → ChargePlus v (b^3) G

theorem local_all : LocalAll := by
  intro K E inst charK elem q a b c t v G hq hp ht he pairs cols
  have ha : 0<a := Nat.pos_of_ne_zero (fun e => by have hh := hp.1;simp [e] at hh)
  have hb : 0<b := Nat.pos_of_ne_zero (fun e => by have hh := hp.2.1;simp [e] at hh)
  by_cases h₂ : q=2
  · subst q
    rcases order_ge (k:=13) le_rfl c 2 with hC|hC
    · simpa only [ChargePlus,Charge,rebate,Mahler.credit,hC,ite_true,add_zero] using
        at_two v jointRules hp.2.1 hp.2.2.1 ha ht he hC pairs cols
    exact dyadic_pole v hp.2.1 hp.2.2.1 ht hp.2.2.2.2.2.1 hC cols
  suffices h : Charge v (b^3) G by simpa [ChargePlus,Charge,rebate,h₂] using h
  by_cases hC : (c^13).factorization q=0
  · by_cases h₃ : q=3
    · subst q
      exact at_three jointRules v hb hp.2.2.1 ha ht he hC pairs cols
    exact good jointRules v hq h₂ h₃ hp.2.1 hp.2.2.1 ha ht he hC
      (order_ge le_rfl b q) pairs cols
  exact poles jointRules v hq h₂ hp.2.1 hp.2.2.1 ht hp.2.2.2.2.2.1 hC cols

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.dyadic_read
#print axioms FC.Thirteen.Dual.dyadic_pole
#print axioms FC.Thirteen.Dual.local_all
