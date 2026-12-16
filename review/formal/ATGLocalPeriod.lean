import PositiveGainShiftColumn

/-! The period-ring input used at a single prime.  Only the evaluation
kernel, divisibility of brackets, Frobenius on brackets and rational shifts
are specified.  No estimate of a layer value is part of this input. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet
variable {A E : Type} [CommRing A] [Field E] {q k : ℕ} {v : Val E}

/-- The period-ring properties used in H, Section 1. We use units
in which the valuation of q is one. -/
structure Period (A : Type) [CommRing A] (q : ℕ) {E : Type} [Field E] (v : Val E) where
  θ : A →+* E
  F : A →+* A
  ξ : A
  π : A
  br : A → Prop
  integral : ∀ a, Ge v (θ a) 0
  ker : ∀ a, θ a=0 ↔ ξ ∣ a
  gen : ξ=(q:A)-π
  brπ : br π
  br1 : br 1
  mul : ∀ {a b}, br a → br b → br (a*b)
  frob : ∀ {a}, br a → F a=a^q
  divide : ∀ {a b}, br a → br b → v (θ a)≤v (θ b) → a ∣ b
  lift : ∀ x, Ge v x 0 → ∃ b, br b ∧ θ b=x
  shift : ℚ → A
  shift0 : shift 0=1
  brShift : ∀ a, 0≤a → br (shift a)
  order : ∀ a, 0≤a → Eqv v (θ (shift a)) (a:ℝ)

namespace Period
variable (p : Period A q v)

def fr : ℕ → A →+* A
  | 0 => RingHom.id A
  | k+1 => p.F.comp (fr k)

theorem fr_zero (a : A) : p.fr 0 a=a := rfl
theorem fr_one (a : A) : p.fr 1 a=p.F a := rfl

theorem fr_br {a : A} (ha : p.br a) (k : ℕ) : p.fr k a=a^(q^k) := by
  induction k with
  | zero => simp [fr_zero]
  | succ k ih =>
    rw [fr,RingHom.comp_apply,ih,map_pow,p.frob ha,← pow_mul,pow_succ',mul_comm q]

theorem br_pow {a : A} (ha : p.br a) (n : ℕ) : p.br (a^n) := by
  induction n with
  | zero => rw [pow_zero];exact p.br1
  | succ n ih => rw [pow_succ];exact p.mul ih ha

theorem mapped {a : A} (ha : p.br a) (k : ℕ) :
    p.θ (p.fr k a)=(p.θ a)^(q^k) := by rw [p.fr_br ha,map_pow]

theorem zero : p.θ p.ξ=0 := (p.ker _).mpr dvd_rfl

theorem eval_pi : p.θ p.π=(q:E) := by
  have he := p.zero
  rw [p.gen,map_sub,map_natCast] at he
  exact (sub_eq_zero.mp he).symm

theorem eval_xi (k : ℕ) : p.θ (p.fr k p.ξ)=(q:E)-(q:E)^(q^k) := by
  rw [p.gen,map_sub,map_natCast,map_sub,map_natCast,p.mapped p.brπ,p.eval_pi]

theorem contact (hq : Nat.Prime q) (hv : Eqv v (q:E) 1) (hk : 1≤k) :
    Eqv v (p.θ (p.fr k p.ξ)) 1 := by
  rw [p.eval_xi]
  apply hv.sub (hv.pow (q^k))
  rw [mul_one]
  exact_mod_cast one_lt_pow₀ hq.one_lt (Nat.ne_of_gt hk)

theorem xi_ne (hq : Nat.Prime q) (hv : Eqv v (q:E) 1) : p.ξ≠0 := by
  intro h
  apply (p.contact hq hv (k:=1) le_rfl).ne
  rw [h,map_zero,map_zero]

theorem congruent (hq : Nat.Prime q) (hv : Eqv v (q:E) 1) (hk : 1≤k) (a : A) :
    Ge v (p.θ (p.fr k a) - (p.θ a)^(q^k)) 1 := by
  obtain ⟨b,hb,he⟩ := p.lift _ (p.integral a)
  obtain ⟨c,hc⟩ := (p.ker (a-b)).mp (by rw [map_sub,he,sub_self])
  rw [← he,← p.mapped hb,← map_sub,← map_sub,hc,map_mul,map_mul]
  simpa only [add_zero] using (p.contact hq hv hk).ge.mul (p.integral (p.fr k c))

theorem pi_dvd (hq : Nat.Prime q) : p.π ∣ p.F p.ξ-p.ξ := by
  rw [p.gen,map_sub,map_natCast,p.frob p.brπ,sub_sub_sub_cancel_left]
  exact dvd_sub dvd_rfl (dvd_pow_self _ hq.ne_zero)

theorem saturated [IsDomain A] (hξ : p.ξ≠0) {a b : A} (ha : p.θ a≠0) (h : a ∣ p.ξ*b) :
    a ∣ b := by
  obtain ⟨c,hc⟩ := h
  have hh := congrArg p.θ hc
  rw [map_mul,p.zero,zero_mul,map_mul,eq_comm] at hh
  obtain ⟨d,rfl⟩ := (p.ker c).mp ((mul_eq_zero.mp hh).resolve_left ha)
  exact ⟨d,mul_left_cancel₀ hξ (by rw [hc];ring)⟩

end Period
end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.Period.contact
#print axioms FC.Fibre.ATG.Local.Period.congruent
#print axioms FC.Fibre.ATG.Local.Period.saturated
