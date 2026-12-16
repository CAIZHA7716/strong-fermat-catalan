import TenthRun
import PowerfulHeight

/-! One arithmetic core for the two real orientations and the Gaussian
orientation of signature (2,3,10). The exceptional prime in the splitting
of a product t * |t² ± 3u²| is 3. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace FC.Tenth
open Fibre Refined Factors
variable {d e c t u q : ℕ}

theorem obstruction (g : ATG.Principle) (hp : Primitive (u^2) (e^5) (3^7*d^10)) : False := by
  have hd : 0<d := by have := hp.2.2.1;by_contra! hn;simp [show d=0 by omega] at this
  have high : Orders 7 (3^7*d^10) := by
    intro p
    rw [Nat.factorization_mul (by decide) (pow_ne_zero 10 hd.ne'),Finsupp.add_apply]
    have h₁ := order_ge (by decide : 7≤7) 3 p
    have h₂ := order_ge (by decide : 7≤10) d p
    omega
  have bound := Multiplicity.bound57 g hp (order_ge le_rfl e) high
  unfold Box mx at bound
  have he' : e < 8*2^20 := width_ok (b:=115) (e:=5) (by decide) (by omega)
  have hd' : d<1400 := by
    by_contra! hh
    have h := Nat.mul_le_mul_left (3^7) (Nat.pow_le_pow_left hh 10)
    omega
  apply Fifth.scan_sound he' _ hp runs
  exact List.mem_filterMap.mpr ⟨d,List.mem_range.mpr hd',ite_eq_left hd⟩

structure Split (t u q c : ℕ) : Prop where
  tpos : 0<t
  upos : 0<u
  qpos : 0<q
  cop : t.Coprime u
  prod : t*q=c^5
  rel : t^2+3*u^2=q ∨ t^2+q=3*u^2 ∨ 3*u^2+q=t^2

theorem Split.three (h : Split t u q c) : 3∣c ↔ 3∣t := by
  constructor
  · intro hh
    have he := h.prod
    have h3 : 3∣t*q := he ▸ dvd_pow hh (by decide : (5:ℕ)≠0)
    rcases Nat.prime_three.dvd_mul.mp h3 with ht|hq
    · exact ht
    have hh := h.rel
    exact Nat.prime_three.dvd_of_dvd_pow (show 3∣t^2 by omega)
  · intro hh
    exact Nat.prime_three.dvd_of_dvd_pow
      (show 3∣c^5 by rw [←h.prod];exact dvd_mul_of_dvd_left hh _)

theorem Split.except (h : Split t u q c) (g : ATG.Principle) : ¬ 3∣c := by
  intro hc
  have ht := h.three.mp hc
  have hq : 3∣q := by
    have := dvd_pow ht (by decide : (2:ℕ)≠0)
    have := h.rel
    omega
  obtain ⟨f,rfl⟩ := ht
  obtain ⟨r,rfl⟩ := hq
  have hr : 3*f^2+u^2=r ∨ 3*f^2+r=u^2 ∨ u^2+r=3*f^2 := by
    have := h.rel
    rw [mul_pow] at this
    omega
  have hcop : (3*f).Coprime r := by
    have h0 := h.cop.pow_right 2
    have hh : (3*f).gcd r ∣ 3*f^2 := by
      rw [pow_two,←mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have hr' := Nat.gcd_dvd_right (3*f) r
    have hd : (3*f).gcd r ∣ u^2 := by
      rcases hr with h₁|h₁|h₁
      · exact (Nat.dvd_add_right hh).mp (h₁.symm ▸ hr')
      · exact h₁ ▸ Nat.dvd_add hh hr'
      · exact (Nat.dvd_add_left hr').mp (h₁.symm ▸ hh)
    exact Nat.eq_one_of_dvd_one (h0.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd)
  have hcop3 : 3 ∣ 3*f := dvd_mul_right _ _
  have hcop' : (3*(3*f)).Coprime r := (hcop.coprime_dvd_left hcop3).mul_left hcop
  obtain ⟨a,b,ha,hb⟩ := gcd_power hcop'
    (show 3*(3*f)*r=c^5 from by rw [←h.prod];ring)
  have ha3 := Nat.prime_three.dvd_of_dvd_pow (show 3∣a^5 by rw [←ha];simp)
  obtain ⟨d,rfl⟩ := ha3
  rw [mul_pow] at ha
  have hf : f=3^3*d^5 := by omega
  have hf' : 3*f^2=3^7*d^10 := by rw [hf];ring
  have cp : (b^5).Coprime (3^7*d^10) := by
    rw [←hb,←hf']
    apply Nat.Coprime.symm
    exact (hcop.coprime_dvd_left hcop3).mul_left ((hcop.coprime_dvd_left (dvd_mul_left _ _)).pow_left 2)
  apply obstruction g (u:=u) (e:=b) (d:=d)
  have ht := h.tpos
  have hq := h.qpos
  have hu := h.upos
  apply make_primitive (by positivity) (by omega) (by rw [←hf'];exact mul_pos (by decide) (pow_pos (by omega) 2)) cp
  rw [←hf',←hb]
  omega

theorem Split.rest (h : Split t u q c) (hc : ¬3∣c) :
    ∃ d e, t=d^5 ∧ q=e^5 ∧ c=d*e ∧ Primitive (3*u^2) (e^5) (d^10) := by
  have ht : ¬3∣t := mt h.three.mpr hc
  have hg := (Nat.prime_three.coprime_iff_not_dvd.mpr ht).symm.mul_right (h.cop.pow_right 2)
  have hcop : t.Coprime q := by
    have hh : t.gcd q ∣ t^2 := (Nat.gcd_dvd_left t q).trans (dvd_pow_self _ (by decide))
    have hr' := Nat.gcd_dvd_right t q
    have hd : t.gcd q ∣ 3*u^2 := by
      rcases h.rel with h₁|h₁|h₁
      · exact (Nat.dvd_add_right hh).mp (h₁.symm ▸ hr')
      · exact h₁ ▸ Nat.dvd_add hh hr'
      · exact (Nat.dvd_add_left hr').mp (h₁.symm ▸ hh)
    exact Nat.eq_one_of_dvd_one (hg.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd)
  obtain ⟨d,e,ht',hq⟩ := gcd_power hcop h.prod
  have h10 : d^10=t^2 := by rw [ht'];ring
  refine ⟨d,e,ht',hq,?_,?_⟩
  · exact Nat.pow_left_injective (by decide : (5:ℕ)≠0) (by change c^5=(d*e)^5;rw [mul_pow,←ht',←hq,h.prod])
  rw [h10,←hq]
  have hu := h.upos
  exact make_primitive (by positivity) h.qpos (pow_pos h.tpos 2)
    (hcop.symm.pow_right 2) (by have := h.rel;omega)

end FC.Tenth
#print axioms FC.Tenth.obstruction
#print axioms FC.Tenth.Split.except
#print axioms FC.Tenth.Split.rest
