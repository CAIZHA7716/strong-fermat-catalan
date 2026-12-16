import ThirteenActive
import ThirteenFlags

/-! Separate the three joint pivot estimates from their use on
the projective coordinates. The applications do not ask for a
uniform shift or an order on the roots at different primes. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Thirteen
open Jet Fibre

structure Rules : Prop where
  two0 : ∀ {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E} {y : K} {g : ℝ},
    Reading j y 2 (3/16) (Test.cost .short) g → Ge v y (3/4) → Diff j y (-1) → 0.008≤g
  two3 : ∀ {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E} {y : K} {g : ℝ},
    Reading j y 2 (1/4) (Test.cost .short) g → Ge v y 1 → Diff j y (-(1/2)) → 0.188≤g
  three : ∀ {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E} {y : K} {g d : ℝ},
    Reading j y 3 0 0 g → Ge v y (1/2) → Diff j y (-d) → 1/2≤d → -(0.245+α*(d-1))≤g

variable {K E : Type} [Field K] [Field E] [CharZero K] {v : Val K} {j : Lift v E}
    {z w x : K} {q m n : ℕ} {d g e : ℝ}

theorem Joint.idle (h : Joint j q z w x (menu m) g) (r : Rules)
    (hq : q.Prime) (h₂ : q≠2) (p : Eisen z w) (he : 0≤e) (hc : InChart j z w x d)
    (hd : 0≤d) (ht : q=3 → 1/2≤d ∧ Near v z w x) :
    idle q d ≤ g+e := by
  apply le_add_of_le_of_nonneg _ he
  unfold FC.Thirteen.idle
  split
  · next h₃ =>
      subst q
      obtain ⟨hm,hn⟩ := ht rfl
      obtain ⟨y,hy,hv,hD⟩ := h.near p hn hc hd
      exact r.three hy hv hD hm
  next h₃ =>
    have h₅ : 5≤q := by
      have hh := hq.two_le
      have h₄ : q≠4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ hq)
      omega
    exact h.large hq h₅ hc hd

theorem Joint.big (h : Joint j q z w x (menu m) g) (r : Rules)
    (hq : q.Prime) (h₂ : q≠2) (p : Eisen z w) (he : 0≤e) (s : At v q)
    (hr : RationalLaw j) (hn : 13≤(n:ℝ))
    (hp : PoleLarge j x (if q=2 then 1 else 0) (if q=3 then 1 else 0) n) :
    big q n ≤ g+e := by
  apply h.idle r hq h₂ p he (big_chart s hr p hn hp) (cost_sign q _).1
  rintro rfl
  refine ⟨by norm_num [bigCost],?_⟩
  obtain ⟨hx,_⟩ := hp
  norm_num at hx
  have hh : 0<(n:ℝ)/6 := by linarith
  have hs : Scale v 0 1 := s
  exact (near_of_unit hs p.flip (hx.ge.down hh.le) (hx.ge.one_sub hh)).reverse
    (fun h => hx.ne (by rw [h,inv_zero]))

theorem Joint.little (h : Joint j q z w x (menu m) g) (r : Rules)
    (hq : q.Prime) (h₂ : q≠2) (p : Eisen z w) (he : 0≤e) (s : At v q)
    (hr : RationalLaw j) (hn : 13≤(n:ℝ))
    (hp : PoleSmall j x (if q=2 then 1 else 0) (if q=3 then 1 else 0) n) :
    little q n ≤ g+e := by
  apply h.idle r hq h₂ p he (little_chart s hr p hn hp) (cost_sign q _).2
  rintro rfl
  refine ⟨by norm_num [littleCost],?_⟩
  obtain ⟨hx,_⟩ := hp
  norm_num at hx
  have hs : Scale v 0 1 := s
  exact near_of_unit hs p (hx.ge.down (by linarith)) (hx.ge.one_sub (by linarith))

theorem poles (r : Rules) {B c : ℕ} {t : ℤ} (a : View K E q t (c^13))
    {G : Quad → ℝ} (hq : q.Prime) (h₂ : q≠2)
    (hb : 0<B) (hc : 0<c^13) (ht : t.natAbs=B) (h : B.gcd (c^13)=1)
    (hm : (c^13).factorization q≠0) (cols : Inputs a B G) : Charge a B G := by
  have hB := other_zero hq h hm
  have h₁ : (c^13).factorization q=13 ∨ 26≤(c^13).factorization q :=
    (multiplicities c q).resolve_left hm
  have hu := ratio_val a.normal hb hc ht
  rw [hB,Nat.cast_zero,zero_sub] at hu
  have s := normal_at a.normal
  have hr := rational_law a.j a.normal hq
  have hn : 13≤((c^13).factorization q:ℝ) := by
    exact_mod_cast (by omega : 13≤(c^13).factorization q)
  obtain ⟨σ,hσ⟩ := group_poles s hr hn hu a.roots
  let τ : Equiv.Perm Quad := Equiv.prodCongr σ (Equiv.refl _)
  unfold Charge
  rw [hB]
  apply permute τ (pole_le h₂ h₁)
  intro i
  have h₀ := hσ i.1 i.2
  unfold quadPay
  by_cases hi : i.1=0
  · rw [ite_eq_left hi] at h₀ ⊢
    exact (cols (τ i)).big r hq h₂ a.pair (a.adjust_pos _) s hr hn h₀
  rw [ite_eq_right hi] at h₀ ⊢
  exact (cols (τ i)).little r hq h₂ a.pair (a.adjust_pos _) s hr hn h₀

end FC.Thirteen
#print axioms FC.Thirteen.poles
