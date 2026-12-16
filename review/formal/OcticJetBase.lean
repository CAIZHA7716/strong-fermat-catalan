import JetArithmetic
import Octic

/-! The octic comparison, starting directly with C(U⁴−1)²=−4BU⁴,
C=z⁴ and x²+C=B. The prime normalization is on positive integers. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.Octic
open Jet

structure Input (x z B : ℕ) : Prop where
  hp : Primitive (x^2) (z^4) B
  he : x^2+z^4=B
  ho : ¬2∣B

def m (q n : ℕ) := (n.factorization q:ℝ)
def e (q : ℕ) : ℝ := if q=2 then 1 else 0

def Place {K : Type} [Field K] (v : Val K) (q : ℕ) : Prop :=
  ∀ n : ℕ, 0<n → Eqv v (n:K) (m q n)

structure Root (K : Type) [Field K] (B z : ℕ) where
  i : K
  U : K
  hi : i^2= -1
  hf : (z:K)^4*(U^4-1)^2= -(B:K)*(4*U^4)

variable {K E : Type} [Field K] [Field E] {v : Val K} {x z B q : ℕ} {u : K}

theorem Input.hx (h : Input x z B) : 0<x := (Sums.bases (by decide) h.hp.1 h.hp.2.1).1
theorem Input.hz (h : Input x z B) : 0<z := (Sums.bases (by decide) h.hp.1 h.hp.2.1).2
theorem Input.hb (h : Input x z B) : 0<B := h.hp.2.2.1
theorem m_nonneg (q n : ℕ) : 0≤m q n := by unfold m;positivity
theorem e_nonneg (q : ℕ) : 0≤e q := by unfold e;split <;> norm_num
theorem e_le (q : ℕ) : e q≤1 := by unfold e;split <;> norm_num

theorem m_pow (q n k : ℕ) : m q (n^k)=(k:ℝ)*m q n := by
  unfold m
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.cast_mul]
theorem m_ne (h : m q B≠0) : q∣B := by
  by_contra hd
  apply h
  unfold m
  rw [Nat.factorization_eq_zero_of_not_dvd hd,Nat.cast_zero]
theorem m_ge (h : m q B≠0) : 1≤m q B := by
  have e' : B.factorization q≠0 := by intro e';apply h;unfold m;rw [e',Nat.cast_zero]
  unfold m
  exact_mod_cast (show 1≤B.factorization q by omega)
theorem big_c (h : m q (z^4)≠0) : 4≤m q (z^4) := by
  rw [m_pow,Nat.cast_ofNat] at h ⊢
  have hz : m q z≠0 := right_ne_zero_of_mul h
  linarith only [m_ge hz]

theorem Input.oddB (h : Input x z B) : m 2 B=0 := by
  unfold m
  rw [Nat.factorization_eq_zero_of_not_dvd h.ho,Nat.cast_zero]

theorem Input.units (h : Input x z B) (hq : q.Prime) (hc : m q (z^4)≠0) :
    m q B=0 ∧ m q x=0 := by
  constructor
  · by_contra hb
    have hh := Nat.dvd_gcd (m_ne hc) (m_ne hb)
    rw [h.hp.2.2.2.2.2.1] at hh
    exact hq.not_dvd_one hh
  · by_contra hx
    have hh := Nat.dvd_gcd ((m_ne hx).trans (dvd_pow_self x (by decide : 2≠0))) (m_ne hc)
    rw [h.hp.2.2.2.1] at hh
    exact hq.not_dvd_one hh

theorem Place.two (hv : Place v q) : Eqv v 2 (e q) := by
  have hh := hv 2 (by decide)
  rw [m,Nat.prime_two.factorization,Finsupp.single_apply] at hh
  simpa [e,eq_comm] using hh

theorem Place.twoCast (hv : Place v q) : Eqv v ((2:ℕ):K) (e q) := by simpa using hv.two

theorem Place.z4 (hv : Place v q) (hz : 0<z) : Eqv v ((z:K)^4) (m q (z^4)) := by
  rw [←Nat.cast_pow]
  exact hv _ (by positivity)

theorem Place.nlog (hv : Place v q) (hq : q.Prime) (j : Lift v E)
    (n : ℕ) (hn : 0<n) : Log j (n:K) (-1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hu := hv n hn
    by_cases h : q∣n
    · have hq' := hv q hq.pos
      rw [m,hq.factorization,Finsupp.single_apply,ite_eq_left rfl,Nat.cast_one] at hq'
      have lq : Log j (q:K) (-1) := by simpa using (diff_nat j q).1.log hq'
      have hp := Nat.div_pos (Nat.le_of_dvd hn h) hq.pos
      have hl := ih (n/q) (Nat.div_lt_self hn hq.one_lt) hp
      have he := lq.mul hl hq'.ne (hv _ hp).ne (by norm_num)
      rwa [←Nat.cast_mul,Nat.mul_div_cancel' h] at he
    · rw [m,Nat.factorization_eq_zero_of_not_dvd h,Nat.cast_zero] at hu
      exact ((diff_nat j n).1.log hu).down (by norm_num)

theorem val_i (v : Val K) (hi : u^2= -1) : Eqv v u 0 := by
  have h : Eqv v (u^2) 0 := by rw [hi];exact (val_one v).neg
  simpa using h.root (by decide)

theorem i_log (hv : Place v q) (j : Lift v E) (hi : u^2= -1) :
    Log j u (-e q) := by
  have h : Log j (u^2) 0 := by
    rw [hi]
    simpa using ((diff_one j).neg (val_one v).ge le_rfl).log (val_one v).neg
  simpa using h.root (val_i v hi).ne hv.twoCast le_rfl

namespace Root
variable (r : Root K B z)

def X := 1-r.U
def Y := r.i*(1+r.U)
def s := (r.U^4+1)/(2*r.U^2)
def t := (r.U^4-1)/(2*r.U^2)

def rot : Root K B z where
  i := r.i
  U := r.i*r.U
  hi := r.hi
  hf := by
    have h4 : r.i^4=1 := by rw [show 4=2*2 by decide,pow_mul,r.hi];norm_num
    rw [mul_pow,h4,one_mul]
    exact r.hf

def neg : Root K B z where
  i := r.i
  U := -r.U
  hi := r.hi
  hf := by rw [show (-r.U)^4=r.U^4 by ring];exact r.hf

variable [CharZero K]

theorem nz (hz : 0<z) : r.U≠0 := by
  intro hu
  have h := r.hf
  rw [hu] at h
  have hz' : (z:K)≠0 := by exact_mod_cast hz.ne'
  norm_num [hz'] at h

def inv (hz : 0<z) : Root K B z where
  i := r.i
  U := r.U⁻¹
  hi := r.hi
  hf := by
    field_simp [r.nz hz]
    linear_combination r.hf

theorem s2 (h : Input x z B) : r.s^2= -((x:K)^2)/(z:K)^4 := by
  have he : (x:K)^2+z^4=(B:K) := by rw [←h.he,Nat.cast_add,Nat.cast_pow,Nat.cast_pow]
  have hz' : (z:K)≠0 := by exact_mod_cast h.hz.ne'
  unfold s
  field_simp [r.nz h.hz]
  linear_combination r.hf+4*r.U^4*he

theorem t2 (hz : 0<z) : r.t^2= -(B:K)/(z:K)^4 := by
  have hz' : (z:K)≠0 := by exact_mod_cast hz.ne'
  unfold t
  field_simp [r.nz hz]
  linear_combination r.hf

theorem u_eq (hz : 0<z) : r.U^2=r.s+r.t := by
  unfold s t;field_simp [r.nz hz];ring

theorem s_eq (hz : 0<z) : r.U^4+1=2*r.s*r.U^2 := by
  unfold s;field_simp [r.nz hz]

theorem t_eq (hz : 0<z) : r.U^4-1=2*r.t*r.U^2 := by
  unfold t;field_simp [r.nz hz]

end Root
end FC.Fibre.Octic
#print axioms FC.Fibre.Octic.Root.s2
#print axioms FC.Fibre.Octic.Root.t2
