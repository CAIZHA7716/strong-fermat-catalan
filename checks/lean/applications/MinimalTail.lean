import MordellTail

/-!
Sixth-power-free coefficients suffice for the converse, and a
nontrivial perfect power cannot be the denominator under the stated
support condition. The last example shows why the support is needed.
-/
set_option autoImplicit false
namespace SFC12
open SFC3.Route

def SixthFree (D : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ p^6 ∣ D.natAbs

def ReducedMordell : Prop :=
  ∀ D X Y : ℤ, ∀ Z : ℕ, SixthFree D →
    D ≠ 0 → X ≠ 0 → Y ≠ 0 → 0 < Z → Nat.Coprime X.natAbs Z →
    Y^2 = X^3 + D * (Z:ℤ)^6 → Supported D Z → Powerful Z →
    D = 1 ∧ Z = 1 ∧ X = 2 ∧ (Y = 3 ∨ Y = -3)

theorem split_reduced {N : ℤ} (hn : N ≠ 0) (hf : Full12 N) :
    ∃ (D : ℤ) (Z : ℕ), SixthFree D ∧ D ≠ 0 ∧ 0 < Z ∧ N = D * (Z:ℤ)^6 ∧
      Supported D Z ∧ Powerful Z ∧ Z ∣ N.natAbs := by
  let ok := fun k : ℕ => ∃ (D : ℤ) (Z : ℕ), D.natAbs = k ∧ 0 < Z ∧
    N = D * (Z:ℤ)^6 ∧ Supported D Z ∧ Powerful Z
  have init : ∃ k, ok k := by
    obtain ⟨D,Z,_,hz,h,s,u,_⟩ := split_full hn hf
    exact ⟨D.natAbs,D,Z,rfl,hz,h,s,u⟩
  classical
  obtain ⟨D,Z,hk,hz,h,s,u⟩ := Nat.find_spec init
  have hd : D ≠ 0 := by intro e; simp [e] at h; exact hn h
  have hd' := Int.natAbs_pos.mpr hd
  have hzd : Z ∣ N.natAbs := by
    rw [h,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact (dvd_pow_self Z (by decide : 6 ≠ 0)).trans (dvd_mul_left _ _)
  refine ⟨D,Z,?_,hd,hz,h,s,u,hzd⟩
  intro p hp hp6
  have hpD : p ∣ D.natAbs := (dvd_pow_self _ (by decide : 6 ≠ 0)).trans hp6
  have hpZ := s p hp hpD
  obtain ⟨E,he⟩ : (p:ℤ)^6 ∣ D := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
    exact hp6
  have hnrm : D.natAbs = p^6 * E.natAbs := by
    rw [he, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hlt : E.natAbs < Nat.find init := by
    rw [← hk,hnrm]
    have e0 : E.natAbs ≠ 0 := by intro he0; simp [he0] at hnrm; omega
    exact lt_mul_of_one_lt_left (by omega) (one_lt_pow₀ hp.one_lt (by decide))
  apply Nat.find_min init hlt
  refine ⟨E,p*Z,rfl,Nat.mul_pos hp.pos hz,?_,?_,?_⟩
  · rw [h,he,Nat.cast_mul,mul_pow]
    ring
  · intro q hq hqe
    apply dvd_mul_of_dvd_right _ _
    exact s q hq (hnrm.symm ▸ dvd_mul_of_dvd_right hqe _)
  · intro q hq hqz
    have hqz' : q ∣ Z := (hq.dvd_mul.mp hqz).elim (fun e => e.trans hpZ) id
    exact dvd_mul_of_dvd_right (u q hq hqz') _

theorem tail_iff_reduced : Tail ↔ ReducedMordell := by
  constructor
  · intro h D X Y Z _
    exact mordell_of_tail h D X Y Z
  intro hm a b N ha hb hn hc eq hf
  obtain ⟨D,Z,hsf,hD,hZ,h,hs,hp,hz⟩ := split_reduced hn hf
  have hg : Nat.Coprime (-b).natAbs Z := by
    rw [Int.natAbs_neg]
    exact Nat.Coprime.of_dvd_right hz (Nat.coprime_iff_gcd_eq_one.mpr hc)
  have he : a^2 = (-b)^3 + D * (Z:ℤ)^6 := by rw [← h, ← eq]; ring
  obtain ⟨d,z,x,y⟩ := hm D (-b) a Z hsf hD (neg_ne_zero.mpr hb) ha.ne' hZ hg he hs hp
  exact ⟨by omega,by omega,by simpa [d,z] using h⟩

theorem no_perfect_power (ht : Tail) {D X Y : ℤ} {Z : ℕ}
    (hD : D ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : 1 < Z) (hc : Nat.Coprime X.natAbs Z)
    (eq : Y^2 = X^3 + D * (Z:ℤ)^6) (hs : Supported D Z) (z k : ℕ) (hk : 2 ≤ k) :
    Z ≠ z^k := by
  obtain ⟨p,hp,hd,hn⟩ := prime_exactly_once ht hD hX hY hZ hc eq hs
  intro he
  rw [he] at hd hn
  exact hn ((pow_dvd_pow _ hk).trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) _))

theorem support_example :
    (11:ℤ)^2 = (-23:ℤ)^3 + 3 * (4:ℤ)^6 ∧ Nat.Coprime 23 4 ∧
      Powerful 4 ∧ ¬ Supported 3 4 := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro p pr hd
    have he : 4 = 2^2 := rfl
    rw [he] at hd ⊢
    exact pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow hd) _
  · intro h
    exact (by decide : ¬ (3:ℕ) ∣ 4) (h 3 Nat.prime_three (by decide))

end SFC12
#print SFC12.ReducedMordell
#check SFC12.tail_iff_reduced
#check SFC12.no_perfect_power
#print axioms SFC12.split_reduced
#print axioms SFC12.tail_iff_reduced
#print axioms SFC12.no_perfect_power
#print axioms SFC12.support_example
