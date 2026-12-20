import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

namespace SFC3.Kernel

def Full (k n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ^ k ∣ n

def Outside (s d u : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ d → p ∣ u → p ^ s ∣ u

structure Split (r n d u : ℕ) : Prop where
  d_pos : 0 < d
  u_pos : 0 < u
  sqfree : Squarefree d
  eq : n = d ^ (2*r+1) * u ^ 2

variable {r k n d u : ℕ}

theorem Split.order (h : Split r n d u) (p : ℕ) :
    n.factorization p = (2*r+1) * d.factorization p + 2 * u.factorization p := by
  rw [h.eq, Nat.factorization_mul (pow_ne_zero _ h.d_pos.ne') (pow_ne_zero _ h.u_pos.ne')]
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

theorem Split.parity (h : Split r n d u) (p : ℕ) :
    d.factorization p = n.factorization p % 2 := by
  have := h.sqfree.natFactorization_le_one p
  rw [h.order p]
  rcases (show d.factorization p = 0 ∨ d.factorization p = 1 by omega) with e | e
  · rw [e, mul_zero]
    omega
  · rw [e, mul_one]
    omega

theorem Split.unique {d' u' : ℕ} (h : Split r n d u) (h' : Split r n d' u') :
    d = d' ∧ u = u' := by
  have ed := Nat.eq_of_factorization_eq h.d_pos.ne' h'.d_pos.ne'
    (fun p => (h.parity p).trans (h'.parity p).symm)
  subst d'
  refine ⟨rfl, Nat.eq_of_factorization_eq h.u_pos.ne' h'.u_pos.ne' ?_⟩
  intro p
  have := (h.order p).symm.trans (h'.order p)
  omega

theorem full_iff_split (hn : 0 < n) (lo : 2*r ≤ k) (hi : k ≤ 2*r+1) :
    Full k n ↔ ∃ d u, Split r n d u ∧ Outside ((k+1)/2) d u := by
  constructor
  · intro h
    obtain ⟨d,e,hd,he,heq,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
    have dvd : d ^ r ∣ e := by
      apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hd.ne') he.ne').mp
      intro p
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hz : d.factorization p = 0
      · simp [hz]
      have hp : p.Prime := by
        by_contra hh
        exact hz (Nat.factorization_eq_zero_of_not_prime d hh)
      have hpd : p ∣ d := by
        by_contra hh
        exact hz (Nat.factorization_eq_zero_of_not_dvd hh)
      have hpn : p ∣ n := heq ▸ dvd_mul_of_dvd_right hpd (e^2)
      have hk := (hp.pow_dvd_iff_le_factorization hn.ne').mp (h p hp hpn)
      have h1 := Nat.factorization_eq_one_of_squarefree hs hp hpd
      rw [← heq, Nat.factorization_mul (pow_ne_zero _ he.ne') hd.ne'] at hk
      simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        h1, mul_one] at hk ⊢
      omega
    obtain ⟨u,hu⟩ := dvd
    have up : 0 < u := Nat.pos_of_ne_zero (fun hz => he.ne' (by rw [hu,hz,mul_zero]))
    have sp : Split r n d u := by
      refine ⟨hd,up,hs,?_⟩
      rw [← heq,hu,pow_succ d (2*r),show 2*r = r*2 by omega,pow_mul]
      ring
    refine ⟨d,u,sp,?_⟩
    intro p hp hpd hpu
    have hpn : p ∣ n := by
      rw [sp.eq]
      exact dvd_mul_of_dvd_right (dvd_pow hpu (by decide : 2 ≠ 0)) _
    have hk := (hp.pow_dvd_iff_le_factorization hn.ne').mp (h p hp hpn)
    rw [sp.order p,Nat.factorization_eq_zero_of_not_dvd hpd,mul_zero] at hk
    apply (hp.pow_dvd_iff_le_factorization up.ne').mpr
    omega
  · rintro ⟨d,u,sp,out⟩ p hp hpn
    apply (hp.pow_dvd_iff_le_factorization hn.ne').mpr
    rw [sp.order p]
    by_cases hpd : p ∣ d
    · rw [Nat.factorization_eq_one_of_squarefree sp.sqfree hp hpd,mul_one]
      omega
    rw [sp.eq] at hpn
    have hpu := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hpn).resolve_left
      (fun h => hpd (hp.dvd_of_dvd_pow h)))
    have := (hp.pow_dvd_iff_le_factorization sp.u_pos.ne').mp (out p hp hpd hpu)
    omega

theorem full_even_iff (hn : 0 < n) (r : ℕ) :
    Full (2*r) n ↔ ∃ d u, Split r n d u ∧ Outside r d u := by
  rw [full_iff_split (r := r) hn le_rfl (by omega), show (2*r+1)/2 = r by omega]

theorem full_odd_iff (hn : 0 < n) (r : ℕ) :
    Full (2*r+1) n ↔ ∃ d u, Split r n d u ∧ Outside (r+1) d u := by
  rw [full_iff_split (r := r) hn (by omega) le_rfl, show (2*r+1+1)/2 = r+1 by omega]

end SFC3.Kernel
