import Difference

namespace SFC3.Contact
open Polynomial

variable {A k : Type*} [CommRing A] [CommRing k] [IsDomain A] [IsDomain k]
  {π : A →+* k} {s t v a b u w : A} {m : ℕ}

/-- Only nonvanishing, and not inversion of the difference quotient, is needed. -/
theorem eliminate (hs : π s = 0) (hu : π u ≠ 0) (hb : π b ≠ 0)
    (hf : -(s^(m+1)*a) = (t-v)*u) (hg : -(s^m*b) = (t-v)*w) :
    s = 0 ∧ t = v := by
  have he : s^m * (b*u-s*a*w) = 0 := by
    linear_combination w*hf - u*hg
  have hn : b*u-s*a*w ≠ 0 := by
    intro h
    have hc := congrArg π h
    simp only [map_sub,map_mul,hs,zero_mul,sub_zero,map_zero] at hc
    exact mul_ne_zero hb hu hc
  have hz : s = 0 := by
    by_contra h
    exact mul_ne_zero (pow_ne_zero _ h) hn he
  have hu' : u ≠ 0 := fun h => hu (by rw [h,map_zero])
  rw [hz,zero_pow (Nat.succ_ne_zero m),zero_mul,neg_zero] at hf
  exact ⟨hz,sub_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_right hu')⟩

variable {f g : Plane A} {V P Q : A[X]}

theorem unique_factors (hV : V.coeff 0 = 0) (hd : π (slope f) ≠ 0)
    (hf : f.eval V = X^(m+1)*P) (hg : g.eval V = X^m*Q)
    (hq : π (Q.coeff 0) ≠ 0) (hs : π s = 0) (ht : π t = 0)
    (ef : point f s t = 0) (eg : point g s t = 0) : s = 0 ∧ t = 0 := by
  obtain ⟨U,hU⟩ := difference_exists f V
  obtain ⟨W,hW⟩ := difference_exists g V
  have hu : π (point U s t) ≠ 0 := by rw [point_residue π hs ht,hU.origin hV]; exact hd
  have hb : π (Q.eval s) ≠ 0 := by rw [eval_residue π hs]; exact hq
  have e := hU.at_point s t
  have h := hW.at_point s t
  rw [ef,zero_sub,hf,eval_mul,eval_pow,eval_X] at e
  rw [eg,zero_sub,hg,eval_mul,eval_pow,eval_X] at h
  obtain ⟨hz,he⟩ := eliminate hs hu hb e h
  exact ⟨hz,by rw [he,hz,← coeff_zero_eq_eval_zero,hV]⟩

theorem unique_coeff (hV : V.coeff 0 = 0) (hd : π (slope f) ≠ 0)
    (hf : ∀ i ≤ m, (f.eval V).coeff i = 0)
    (hg : ∀ i < m, (g.eval V).coeff i = 0)
    (hq : π ((g.eval V).coeff m) ≠ 0)
    (hs : π s = 0) (ht : π t = 0)
    (ef : point f s t = 0) (eg : point g s t = 0) : s = 0 ∧ t = 0 := by
  obtain ⟨P,hP⟩ := X_pow_dvd_iff.mpr (show ∀ i < m+1, (f.eval V).coeff i = 0 from
    fun i hi => hf i (Nat.le_of_lt_succ hi))
  obtain ⟨Q,hQ⟩ := X_pow_dvd_iff.mpr hg
  rw [hQ,coeff_X_pow_mul',ite_eq_left (le_refl m),Nat.sub_self] at hq
  exact unique_factors hV hd hP hQ hq hs ht ef eg

structure Certificate (π : A →+* k) (f g : Plane A) (V : A[X]) (m : ℕ) : Prop where
  pos : 0 < m
  origin : V.coeff 0 = 0
  regular : π (slope f) ≠ 0
  cancel : ∀ i ≤ m, (f.eval V).coeff i = 0
  lower : ∀ i < m, (g.eval V).coeff i = 0
  lead : π ((g.eval V).coeff m) ≠ 0

theorem Certificate.iff_origin (c : Certificate π f g V m) (hs : π s = 0) (ht : π t = 0) :
    point f s t = 0 ∧ point g s t = 0 ↔ s = 0 ∧ t = 0 := by
  constructor
  · exact fun h => unique_coeff c.origin c.regular c.cancel c.lower c.lead hs ht h.1 h.2
  · rintro ⟨rfl,rfl⟩
    rw [← graph_origin c.origin,← graph_origin c.origin g]
    exact ⟨c.cancel 0 (Nat.zero_le _),c.lower 0 c.pos⟩

end SFC3.Contact
