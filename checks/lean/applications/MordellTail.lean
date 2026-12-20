import TailRoute
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
An exact translation of the signed twelve-full statement to integral
coordinates for points on Mordell curves. The hypotheses in this file
are explicit. No height bound or point search is assumed by the equivalence.
-/
set_option autoImplicit false
namespace SFC12
open SFC3.Route

def Powerful (Z : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Z → p ^ 2 ∣ Z

def Supported (D : ℤ) (Z : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ D.natAbs → p ∣ Z

/-- x=X/Z² and y=Y/Z³ with nonzero numerators. -/
def MordellStatement : Prop :=
  ∀ D X Y : ℤ, ∀ Z : ℕ,
    D ≠ 0 → X ≠ 0 → Y ≠ 0 → 0 < Z → Nat.Coprime X.natAbs Z →
    Y^2 = X^3 + D * (Z:ℤ)^6 → Supported D Z → Powerful Z →
    D = 1 ∧ Z = 1 ∧ X = 2 ∧ (Y = 3 ∨ Y = -3)

theorem full_of_supported {D : ℤ} {Z : ℕ} (hs : Supported D Z) (hp : Powerful Z) :
    Full12 (D * (Z:ℤ)^6) := by
  intro p pr hd
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hd ⊢
  have hz : p ∣ Z := (pr.dvd_mul.mp hd).elim (hs p pr) pr.dvd_of_dvd_pow
  have h := pow_dvd_pow_of_dvd (hp p pr hz) 6
  rw [← pow_mul] at h
  exact h.trans (dvd_mul_left _ _)

theorem mordell_of_tail (ht : Tail) : MordellStatement := by
  intro D X Y Z hD hX hY hZ hc he hs hp
  have hZ' : (Z:ℤ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hcD : Nat.Coprime X.natAbs D.natAbs := by
    apply Nat.coprime_of_dvd
    intro p pr hpx hpd
    exact pr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpx (hs p pr hpd))
  have hg : Int.gcd (-X) (D * (Z:ℤ)^6) = 1 := by
    change Nat.gcd (-X).natAbs (D * (Z:ℤ)^6).natAbs = 1
    simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact (hcD.mul_right (hc.pow_right 6)).gcd_eq_one
  have eq : |Y|^2 + (-X)^3 = D * (Z:ℤ)^6 := by
    rw [sq_abs, he]
    ring
  obtain ⟨hy,hx,h⟩ := ht _ _ _ (abs_pos.mpr hY) (neg_ne_zero.mpr hX)
    (mul_ne_zero hD (pow_ne_zero _ hZ')) hg eq (full_of_supported hs hp)
  have hd : Z ∣ 1 := by
    have h' : (Z:ℤ) ∣ 1 := by
      rw [← h]
      exact (dvd_pow_self _ (by decide : 6 ≠ 0)).trans (dvd_mul_left _ _)
    exact_mod_cast h'
  obtain rfl := Nat.eq_one_of_dvd_one hd
  simp at h
  exact ⟨h,rfl,by omega,by rcases le_total 0 Y with hy0|hy0
                           · rw [abs_of_nonneg hy0] at hy; omega
                           · rw [abs_of_nonpos hy0] at hy; omega⟩

/-- The choice Z = rad(|N|)² suffices, even when N is negative. -/
theorem split_full {N : ℤ} (hn : N ≠ 0) (hf : Full12 N) :
    ∃ (D : ℤ) (Z : ℕ), D ≠ 0 ∧ 0 < Z ∧ N = D * (Z:ℤ)^6 ∧
      Supported D Z ∧ Powerful Z ∧ Z ∣ N.natAbs := by
  let r := ∏ p ∈ N.natAbs.primeFactors, p
  have hn' : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hr : 0 < r := Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  have hd : r ^ 12 ∣ N.natAbs := by
    unfold r
    rw [← Finset.prod_pow]
    refine dvd_trans (b := ∏ p ∈ N.natAbs.primeFactors, p ^ N.natAbs.factorization p)
      (Finset.prod_dvd_prod_of_dvd _ _ (fun p h => ?_)) ?_
    · have pr := Nat.prime_of_mem_primeFactors h
      exact pow_dvd_pow _ ((pr.pow_dvd_iff_le_factorization hn').mp
        (hf p pr (Nat.dvd_of_mem_primeFactors h)))
    · have heq := Nat.prod_factorization_pow_eq_self hn'
      change (∏ p ∈ N.natAbs.primeFactors, p ^ N.natAbs.factorization p) = N.natAbs at heq
      exact heq.dvd
  have hd' : ((↑(r^2:ℕ) : ℤ)^6) ∣ N := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast, ← pow_mul]
    exact hd
  obtain ⟨D,h⟩ := hd'
  rw [mul_comm] at h
  have hD : D ≠ 0 := by intro h0; simp [h0] at h; exact hn h
  have hz : r^2 ∣ N.natAbs := (pow_dvd_pow r (by decide : 2 ≤ 12)).trans hd
  have ha : ∀ p : ℕ, p.Prime → p ∣ N.natAbs → p ∣ r := by
    intro p pr hp
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q) (pr.mem_primeFactors hp hn')
  refine ⟨D,r^2,hD,pow_pos hr _,h,?_,?_,hz⟩
  · intro p pr hp
    have d : D.natAbs ∣ N.natAbs := Int.natAbs_dvd_natAbs.mpr ⟨_,h⟩
    exact (ha p pr (hp.trans d)).trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  · intro p pr hp
    exact pow_dvd_pow_of_dvd (ha p pr (hp.trans hz)) 2

theorem tail_of_mordell (hm : MordellStatement) : Tail := by
  intro a b N ha hb hn hc eq hf
  obtain ⟨D,Z,hD,hZ,h,hs,hp,hz⟩ := split_full hn hf
  have hg : Nat.Coprime (-b).natAbs Z := by
    rw [Int.natAbs_neg]
    exact Nat.Coprime.of_dvd_right hz (Nat.coprime_iff_gcd_eq_one.mpr hc)
  have he : a^2 = (-b)^3 + D * (Z:ℤ)^6 := by rw [← h, ← eq]; ring
  obtain ⟨d,z,x,y⟩ := hm D (-b) a Z hD (neg_ne_zero.mpr hb) ha.ne' hZ hg he hs hp
  exact ⟨by omega,by omega,by simpa [d,z] using h⟩

theorem tail_iff_mordell : Tail ↔ MordellStatement :=
  ⟨mordell_of_tail,tail_of_mordell⟩

theorem prime_exactly_once (ht : Tail) {D X Y : ℤ} {Z : ℕ}
    (hD : D ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : 1 < Z) (hc : Nat.Coprime X.natAbs Z)
    (eq : Y^2 = X^3 + D * (Z:ℤ)^6) (hs : Supported D Z) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Z ∧ ¬ p^2 ∣ Z := by
  by_contra! h
  have e := mordell_of_tail ht D X Y Z hD hX hY (by omega) hc eq hs h
  exact hZ.ne e.2.1.symm

end SFC12
#print SFC12.MordellStatement
#check SFC12.tail_iff_mordell
#check SFC12.prime_exactly_once
#print axioms SFC12.tail_iff_mordell
#print axioms SFC12.prime_exactly_once
