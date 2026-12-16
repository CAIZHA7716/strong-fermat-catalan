import Dual24Tests
import Dual24Passive
import Dual24Roots

/-! A single inequality at each place of the quartic splitting field.
The real weights follow the local permutation, not a choice of
global ordering of the roots. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Thirteen.Dual
open Jet Fibre Refined Real


variable {K E : Type} [Field K] [CharZero K] [Field E] {v : Val K} {j : Lift v E}
    {z w x : K} {a b c N q : ℕ} {t : ℤ} {g : ℝ}

theorem off_poles (hv : Normal v q) (hq : q.Prime) (pair : Eisen z w)
    (ha : 0<a) (hb : 0<b) (hc : 0<N) (ht : t.natAbs=b^3)
    (he : ((N:ℤ)-t).natAbs=a^2) (hn : N.factorization q=0)
    (f : fiber (t:K) (N:K) x)
    (cols : Marked.Joint spectrum j q z w x (choices q (N.factorization q)) g) :
    demand q (N.factorization q) ≤ g+(extra v z w x + credit q ((b^3).factorization q)) := by
  have h₀ := extra_nonneg (normal_at hv) pair x
  obtain ⟨hf,hX⟩ := Dual24Local.from_fiber hc f
  by_cases h₂ : q=2
  · subst q
    have hh := idle_two cols (Dual24Local.at_two j hv pair ha hb hc ht he hn hf hX)
    norm_num only [demand,hn,Nat.cast_zero,mul_zero,ite_true,show (2:ℕ)≠3 by decide,ite_false]
    linarith only [hh,h₀]
  by_cases h₃ : q=3
  · subst q
    have hh := idle_three cols (Or.inr rfl)
      (Dual24Local.three_flag j hv pair ha hb hc ht he hn hf hX)
    norm_num [demand,hn,credit]
    linarith only [hh,h₀]
  have h₅ : 5≤q := by
    have hh := hq.two_le
    have h₄ : q≠4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ hq)
    omega
  have hh := idle_large cols hq h₅
    (Dual24Local.at_other j hv pair hq h₂ h₃ ha hb hc ht he hn hf hX)
  simp only [demand,hn,credit,h₂,h₃,ite_false,false_and,Nat.cast_zero,mul_zero]
  linarith only [hh,h₀]

theorem local_bound (s : Roots.Table K t (c^13)) (hv : Normal v q) (hq : q.Prime)
    (hp : Primitive (a^2) (b^3) (c^13)) (ht : t.natAbs=b^3)
    (he : (((c^13:ℕ):ℤ)-t).natAbs=a^2) {G : Quad → ℝ}
    (cols : ∀ i, Marked.Joint spectrum j q s.z (s.z^2) (s.point i)
      (choices q ((c^13).factorization q)) (G i)) :
    24*demand q ((c^13).factorization q) ≤
      ∑ i, (G i+(extra v s.z (s.z^2) (s.point i) + credit q ((b^3).factorization q))) := by
  have ha : 0<a := Nat.pos_of_ne_zero (fun e => by have := hp.1; simp [e] at this)
  have hb : 0<b := Nat.pos_of_ne_zero (fun e => by have := hp.2.1; simp [e] at this)
  have ht' : t≠0 := by have := hp.2.1;omega
  have hc := hp.2.2.1
  have pair := eisen s.hz
  let e := fun i => extra v s.z (s.z^2) (s.point i) + credit q ((b^3).factorization q)
  by_cases hn : (c^13).factorization q=0
  · exact Thirteen.constant (g:=G) (e:=e)
      (fun i => off_poles hv hq pair ha hb hc ht he hn (s.fiber_all ht' i.1 i.2) (cols i))
  have hm : 13≤(c^13).factorization q := by
    have h := (multiplicities c q).resolve_left hn
    omega
  have hf : Dual24Local.Quartic (((t:ℚ)/(c^13:ℕ):ℚ):K) s.W := s.factors
  obtain ⟨σ,hσ⟩ := Dual24Local.at_poles j hv pair hq hp.2.1 hc ht hp.2.2.2.2.2.1
    hm hf (Y:=fun i k => parameter (s.U i k)) (X:=s.U) (s.square ht' hc)
    (fun i k => (Dual24Local.from_fiber hc (s.fiber_all ht' i k)).2)
  let τ : Equiv.Perm Quad := Equiv.prodCongr σ (Equiv.refl _)
  apply Thirteen.permute (g:=G) (e:=e) τ (pay_average q hm)
  intro i
  have hh := pay_read (cols (τ i)) hq hm (hσ i.1 i.2)
  have hcredit : 0≤credit q ((b^3).factorization q) := by unfold credit;split <;> norm_num
  have hq' : quadPay (flat (polePay q ((c^13).factorization q) false))
      (flat (polePay q ((c^13).factorization q) true)) i =
      polePay q ((c^13).factorization q) (decide (i.1≠0)) := by
    by_cases hi : i.1=0 <;> simp [quadPay,flat,hi]
  unfold e
  rw [hq',← add_assoc]
  exact le_add_of_le_of_nonneg hh hcredit

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.local_bound
