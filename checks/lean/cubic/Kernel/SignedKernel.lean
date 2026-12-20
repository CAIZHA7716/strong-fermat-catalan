import Parity
import Mathlib.RingTheory.Coprime.Lemmas

namespace SFC3.Kernel

def Full12 (N : ℤ) : Prop := Full 12 N.natAbs

structure Decomposition (N D : ℤ) (d u m : ℕ) : Prop where
  split : Split 6 N.natAbs d u
  outside : Outside 6 d u
  abs_eq : D.natAbs = d
  nonzero : D ≠ 0
  same_sign : D.sign = N.sign
  m_eq : m = d ^ 6 * u
  m_pos : 0 < m
  eq : D * (m : ℤ) ^ 2 = N
  divides : d ^ 13 ∣ N.natAbs

variable {N D b : ℤ} {d u m : ℕ}

theorem decompose (hn : N ≠ 0) (full : Full12 N) :
    ∃ (D : ℤ) (d u m : ℕ), Decomposition N D d u m := by
  obtain ⟨d,u,sp,out⟩ := (full_even_iff (Int.natAbs_pos.mpr hn) 6).mp full
  let m := d^6 * u
  have hm : 0 < m := Nat.mul_pos (pow_pos sp.d_pos 6) sp.u_pos
  have hd := sp.d_pos
  have hdiv : d^13 ∣ N.natAbs := ⟨u^2,sp.eq⟩
  have e : (d : ℤ) * (m : ℤ)^2 = (N.natAbs : ℤ) := by
    have he : d * m^2 = N.natAbs := by
      rw [sp.eq]
      unfold m
      ring
    exact_mod_cast he
  rcases lt_or_gt_of_ne hn with neg | pos
  · refine ⟨-(d : ℤ),d,u,m,sp,out,by omega,by omega,?_,rfl,hm,?_,hdiv⟩
    · rw [Int.sign_eq_neg_one_of_neg (by omega),Int.sign_eq_neg_one_of_neg neg]
    · rw [neg_mul,e]
      omega
  · refine ⟨d,d,u,m,sp,out,by omega,by omega,?_,rfl,hm,?_,hdiv⟩
    · rw [Int.sign_eq_one_of_pos (by omega),Int.sign_eq_one_of_pos pos]
    · rw [e]
      omega

theorem Decomposition.full (h : Decomposition N D d u m) : Full12 N :=
  (full_even_iff (show 0 < N.natAbs by
    rw [h.split.eq]
    exact Nat.mul_pos (pow_pos h.split.d_pos _) (pow_pos h.split.u_pos _)) 6).mpr
      ⟨d,u,h.split,h.outside⟩

theorem Decomposition.unique {D' : ℤ} {d' u' m' : ℕ}
    (h : Decomposition N D d u m) (h' : Decomposition N D' d' u' m') :
    D = D' ∧ d = d' ∧ u = u' ∧ m = m' := by
  obtain ⟨ed,eu⟩ := h.split.unique h'.split
  have em : m = m' := by rw [h.m_eq, h'.m_eq, ed, eu]
  refine ⟨?_,ed,eu,em⟩
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast h.m_pos.ne'
  apply mul_right_cancel₀ (pow_ne_zero 2 hm)
  rw [h.eq, em, h'.eq]

theorem Decomposition.coprime (h : Decomposition N D d u m) (cop : Int.gcd b N = 1) :
    Int.gcd b (m : ℤ) = 1 := by
  have hd : (m : ℤ) ∣ N := by
    rw [← h.eq,sq]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact Int.isCoprime_iff_gcd_eq_one.mp
    ((Int.isCoprime_iff_gcd_eq_one.mpr cop).of_isCoprime_of_dvd_right hd)

theorem cutoff : (138250 : ℕ)^13 < 2^222 ∧ (2 : ℕ)^222 ≤ 138251^13 := by
  decide +kernel

theorem Decomposition.bound (h : Decomposition N D d u m) (lt : N.natAbs < 2^222) :
    D.natAbs ≤ 138250 := by
  rw [h.abs_eq]
  have hn : 0 < N.natAbs := by
    rw [h.split.eq]
    exact Nat.mul_pos (pow_pos h.split.d_pos _) (pow_pos h.split.u_pos _)
  have hlt := lt_of_le_of_lt (Nat.le_of_dvd hn h.divides) lt
  by_contra! bad
  exact (not_le_of_gt hlt) (cutoff.2.trans (Nat.pow_le_pow_left bad 13))

end SFC3.Kernel
