import LiteratureSigns

/-! Sign-independent reduction for the entire range n ≥ 12. -/
set_option autoImplicit false
namespace SFC3.Route
open FC

def Full12 (N : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ N.natAbs → p^12 ∣ N.natAbs

def Tail : Prop :=
  ∀ a b N : ℤ, 0 < a → b ≠ 0 → N ≠ 0 → Int.gcd b N = 1 →
    a^2+b^3=N → Full12 N → a=3 ∧ b= -2 ∧ N=1

theorem full12_of_abs_pow {N : ℤ} {z n : ℕ} (hn : 12 ≤ n) (he : N.natAbs = z^n) :
    Full12 N := by
  intro p hp hd
  rw [he] at hd ⊢
  exact (pow_dvd_pow p hn).trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) n)

/-- All three summand arrangements, also for even n. Negate the power value
in the reverse case. Its absolute value is unchanged. -/
theorem signed_values {a y z n : ℕ} (hp : Primitive (a^2) (y^3) (z^n)) :
    ∃ b N : ℤ, (a:ℤ)^2+b^3=N ∧ b.natAbs=y ∧ N.natAbs=z^n := by
  rcases hp.2.2.2.2.2.2 with eq|eq|eq
  · exact ⟨y,(z^n:ℕ),by exact_mod_cast eq,rfl,rfl⟩
  · have h : (a:ℤ)^2+((z^n:ℕ):ℤ)=(y:ℤ)^3 := by exact_mod_cast eq
    exact ⟨-(y:ℤ),-((z^n:ℕ):ℤ),by linarith,by simp,by simp⟩
  · have h : (y:ℤ)^3+((z^n:ℕ):ℤ)=(a:ℤ)^2 := by exact_mod_cast eq
    exact ⟨-(y:ℤ),((z^n:ℕ):ℤ),by linarith,by simp,rfl⟩

theorem tail_exact (ht : Tail) {a y z n : ℕ} (hn : 12 ≤ n)
    (hp : Primitive (a^2) (y^3) (z^n)) : a=3 ∧ y=2 ∧ z=1 := by
  obtain ⟨ha,hy,_,hg⟩ := Papers.bases (by decide) (by decide) (by omega) hp
  obtain ⟨b,N,eq,hb,hN⟩ := signed_values hp
  have hz := hp.2.2.1
  have hc : Int.gcd b N = 1 := by
    change Nat.gcd b.natAbs N.natAbs = 1
    rw [hb,hN]
    exact (hg.pow_right n).gcd_eq_one
  obtain ⟨ha',hb',hN'⟩ := ht a b N (by omega) (by omega) (by omega) hc eq
    (full12_of_abs_pow hn hN)
  have hu : z^n = 1 := by rw [← hN,hN'];rfl
  have hd : z ∣ 1 := hu ▸ dvd_pow_self z (by omega : n ≠ 0)
  exact ⟨by omega,by omega,Nat.eq_one_of_dvd_one hd⟩

theorem tail_covers (ht : Tail) (n : ℕ) (hn : 12 ≤ n) : Covers 2 3 n := by
  intro a y z hp
  obtain ⟨rfl,rfl,rfl⟩ := tail_exact ht hn hp
  rw [one_pow]
  unfold Listed
  decide +kernel

end SFC3.Route
#print SFC3.Route.Full12
#print SFC3.Route.Tail
#check SFC3.Route.tail_exact
#check SFC3.Route.tail_covers
#print axioms SFC3.Route.full12_of_abs_pow
#print axioms SFC3.Route.signed_values
#print axioms SFC3.Route.tail_exact
#print axioms SFC3.Route.tail_covers
