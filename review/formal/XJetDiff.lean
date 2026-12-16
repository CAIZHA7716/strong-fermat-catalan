import XJetBase
import JetPoly

/-! The first derivative of t. At order two the logarithmic
coefficient of its fourth power is integral. This prevents a
spurious extra half-unit of loss in the quartic case. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.X
open Jet

variable {K E : Type} [Field K] [Field E] {v : Val K}
  {n A B C q : ℕ} {a b t : K} {d : ℝ}

theorem e₂v (hv : Normal v q) : Eqv v 2 (e₂ q) := (normal_at hv).two

theorem e₃v (hv : Normal v q) : Eqv v ((3:ℕ):K) (e₃ q) := by
  have ht : Eqv v 3 (e₃ q) := (normal_at hv).three
  simpa using ht

theorem e₄v (hv : Normal v q) : Eqv v ((4:ℕ):K) (2*e₂ q) := by
  have ht : Eqv v 4 (2*e₂ q) := (normal_at hv).four
  simpa using ht

theorem log_nat_zero (j : Lift v E) (hv : Normal v q) (hb : 0<B) (h : ν q B=0) :
    Log j (B:K) 0 := by
  have hu : Eqv v (B:K) (ν q B) := hv _ hb
  rw [h] at hu
  simpa using (diff_nat j B).1.log hu

theorem log_nat_two (j : Lift v E) (hv : Normal v 2) (hb : 0<B) (h : ν 2 B=2) :
    Log j (B:K) 0 := by
  have hd : 2^2∣B := (Nat.prime_two.pow_dvd_iff_le_factorization hb.ne').mpr (by
    unfold ν Octic.m at h
    exact_mod_cast h.ge)
  obtain ⟨a,rfl⟩ := hd
  have hp : 0<a := Nat.pos_of_mul_pos_left hb
  have h2 : Eqv v 2 1 := e₂v hv
  have h2' : Eqv v ((2:ℕ):K) 1 := by simpa using h2
  have l2 : Log j ((2:K)^2) 0 :=
    (((diff_two j).log h2).pow h2.ne h2' (by norm_num)).down (by norm_num)
  have hvb : Eqv v ((2:K)^2*(a:K)) 2 := by
    rw [←h,←Nat.cast_ofNat (n:=2),←Nat.cast_pow,←Nat.cast_mul]
    exact hv _ hb
  have hu : Eqv v (a:K) 0 := by
    have ht := hvb.div (h2.pow 2)
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ h2.ne)] at ht
    norm_num at ht;exact ht
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact l2.mul (by simpa using (diff_nat j a).1.log hu) (pow_ne_zero _ h2.ne) hu.ne le_rfl

theorem log_side (j : Lift v E) (hv : Normal v q) (hb : 0<B) (hc : 0<C)
    (hs : Signed ((C:K)*t) (B:K)) (hB : Log j (B:K) d) (hC : Log j (C:K) d)
    (hd : d≤0) : Log j t d := by
  have hb' : Eqv v (B:K) (ν q B) := hv _ hb
  have hc' : Eqv v (C:K) (ν q C) := hv _ hc
  exact (hs.log hB hb'.ne hd).cancel hC hc'.ne (right_ne_zero_of_mul (hs.val hb').ne) hd

theorem log_side₁ (j : Lift v E) (hv : Normal v q) (hq : q.Prime) (hb : 0<B) (hc : 0<C)
    (hs : Signed ((C:K)*t) (B:K)) : Log j t (-1) :=
  log_side j hv hb hc hs (Gauss.Jets.nlog j hv hq B hb)
    (Gauss.Jets.nlog j hv hq C hc) (by norm_num)

def baseLoss (n q : ℕ) : ℝ := if q=2 then (if n=4 then 1 else 5/4) else 0

theorem base_le (n q : ℕ) : e₂ q≤baseLoss n q := by
  unfold e₂ Octic.e baseLoss;split_ifs <;> norm_num

namespace Param

variable (p : Param K A B C)

theorem dt_unit (h : Input n A B C) (hv : Normal v q) (j : Lift v E)
    (hb : ν q B=0) (hc : ν q C=0) : Diff j p.t (-(2*e₂ q)) := by
  have h4 := log_side j hv h.hp.2.1 h.hp.2.2.1 p.ht
    (log_nat_zero j hv h.hp.2.1 hb) (log_nat_zero j hv h.hp.2.2.1 hc) le_rfl
  have ht := p.tVal h hv
  exact ((h4.root ht.ne (e₄v hv) le_rfl).diff ht.ge).down (by linarith only [hb,hc])

theorem dt_base (h : Input n A B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E)
    (hc : ν q C=0) : Diff j p.t (-baseLoss n q-e₂ q) := by
  have ht := p.tVal h hv
  have h4 := log_side₁ j hv hq h.hp.2.1 h.hp.2.2.1 p.ht
  have hd := (h4.root ht.ne (e₄v hv) (by norm_num)).diff ht.ge
  rcases h.bb q with hb|hb|⟨h2,(⟨hn,hb⟩|⟨hn,hb⟩)⟩
  · have hu : ν q B=0 := by unfold ν Octic.m;exact_mod_cast hb
    exact (p.dt_unit h hv j hu hc).down (by linarith only [base_le n q])
  · have hu : 4≤ν q B := by unfold ν Octic.m;exact_mod_cast hb
    exact hd.down (by linarith only [hu,hc,base_le n q])
  · subst q
    have hu : ν 2 B=2 := by unfold ν Octic.m;exact_mod_cast hb
    have hl := log_side j hv h.hp.2.1 h.hp.2.2.1 p.ht
      (log_nat_two j hv h.hp.2.1 hu) (log_nat_zero j hv h.hp.2.2.1 hc) le_rfl
    exact ((hl.root ht.ne (e₄v hv) le_rfl).diff ht.ge).down (by linarith only [hu,hc,base_le n 2])
  · subst q;subst n
    have hu : ν 2 B=3 := by unfold ν Octic.m;exact_mod_cast hb
    exact hd.down (by norm_num [hu,hc,e₂,Octic.e,baseLoss])

theorem r_diff (hv : Normal v q) (j : Lift v E)
    {a d h : ℝ} (ht : Ge v p.t 0) (hs : Eqv v (1-p.t) a)
    (he : a≤e₂ q) (hd : d≤0) (hh : e₂ q≤h) (hh' : -h≤e₂ q-2*a+d)
    (dt : Diff j p.t d) : Diff j p.R (-h) := by
  have h2 := e₂v hv
  have hi := Octic.val_i v p.hi
  have heq : p.R=2*p.i/(1-p.t)-p.i := by
    rw [R]
    field_simp [hs.ne]
    ring
  have hu : Eqv v (2*p.i/(1-p.t)) (e₂ q-a) := by simpa using (h2.mul hi).div hs
  have h0 : 0≤h := (Octic.e_nonneg q).trans hh
  have h₁ : -h-(e₂ q-a)≤0 := by linarith
  have li : Log j p.i (-e₂ q) := Octic.i_log hv j p.hi
  have ln : Log j (2*p.i) (-h-(e₂ q-a)) :=
    (((diff_two j).log h2).down (by linarith)).mul (li.down (by linarith)) h2.ne hi.ne h₁
  have dx := ((diff_one j).down hd).sub dt (val_one v).ge ht hd
  have lq := ln.div ((dx.log hs).down (by linarith)) (mul_ne_zero h2.ne hi.ne) hs.ne h₁
  rw [heq]
  exact ((lq.diff hu.ge).down (by linarith)).sub ((li.diff hi.ge).down (by linarith))
    (hu.ge.down (by linarith)) hi.ge (by linarith)

end Param
end FC.Fibre.X
#print axioms FC.Fibre.X.Param.dt_base
#print axioms FC.Fibre.X.Param.r_diff
