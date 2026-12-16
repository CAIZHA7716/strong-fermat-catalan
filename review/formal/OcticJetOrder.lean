import OcticJetBase

/-! Absolute order of U, and the quarter-unit from the common row
factor at two when C is a unit. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Octic
open Jet

variable {K : Type} [Field K] {v : Val K} {x z B q : ℕ} {d a : ℝ} {u : K}

theorem split_half (h2 : Eqv v 2 1) (ha' : a<2)
    (h : Eqv v (u^2-1) a) :
    Eqv v (1-u) (a/2) ∧ Eqv v (1+u) (a/2) := by
  have h' : Eqv v ((1-u)*(1+u)) a := by rw [show (1-u)*(1+u)= -(u^2-1) by ring];exact h.neg
  obtain ⟨i,hi⟩ := Jet.finite v (left_ne_zero_of_mul h'.ne)
  obtain ⟨j,hj⟩ := Jet.finite v (right_ne_zero_of_mul h'.ne)
  have hs := (hi.mul hj).unique h'
  have hij : i=j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · have hh := hi.add_ge hj.ge lt
      rw [show 1-u+(1+u)=2 by ring] at hh
      linarith only [hs,lt,ha',hh.unique h2]
    · exact eq
    · have hh := hj.add_ge hi.ge gt
      rw [show 1+u+(1-u)=2 by ring] at hh
      linarith only [hs,gt,ha',hh.unique h2]
  rw [show a/2=i by linarith only [hs,hij]]
  exact ⟨hi,hij.symm ▸ hj⟩

namespace Root

variable [CharZero K] (r : Root K B z)

theorem vs (h : Input x z B) (hv : Place v q) :
    Eqv v r.s (m q x-m q (z^4)/2) := by
  have hs : Eqv v (r.s^2) (2*m q x-m q (z^4)) := by
    rw [r.s2 h]
    simpa using ((hv _ h.hx).pow 2).neg.div (hv.z4 h.hz)
  convert hs.root (by decide) using 1
  push_cast;ring

theorem vt (h : Input x z B) (hv : Place v q) :
    Eqv v r.t ((m q B-m q (z^4))/2) := by
  have ht : Eqv v (r.t^2) (m q B-m q (z^4)) := by
    rw [r.t2 h.hz];exact (hv _ h.hb).neg.div (hv.z4 h.hz)
  simpa using ht.root (by decide)

theorem vu_pos (h : Input x z B) (hv : Place v q) (hq : q.Prime)
    (hu : Eqv v r.U d) (hd : 0<d) :
    m q (z^4)≠0 ∧ d=m q (z^4)/4-e q/2 := by
  have hs := (hv.two.mul (r.vs h hv)).mul (hu.pow 2)
  rw [←r.s_eq h.hz,add_comm] at hs
  have h4 := (val_one v).add_ge (hu.pow 4).ge (by positivity)
  have hh := hs.unique h4
  push_cast at hh
  have hc : m q (z^4)≠0 := by
    intro hc
    linarith only [hh,hc,hd,e_nonneg q,m_nonneg q x]
  exact ⟨hc,by linarith only [hh,(h.units hq hc).2]⟩

theorem vu (h : Input x z B) (hv : Place v q) (hq : q.Prime)
    (hu : Eqv v r.U d) :
    |d|=if m q (z^4)=0 then 0 else m q (z^4)/4-e q/2 := by
  rcases lt_trichotomy d 0 with lt|eq|gt
  · obtain ⟨hc,hh⟩ := (r.inv h.hz).vu_pos h hv hq hu.inv (neg_pos.mpr lt)
    rw [ite_eq_right hc,abs_of_neg lt,hh]
  · subst d
    have hl : Ge v (r.U^4+1) 0 :=
      (by simpa using (hu.pow 4).ge : Ge v (r.U^4) 0).add (val_one v).ge
    have hs := (hv.two.mul (r.vs h hv)).mul (hu.pow 2)
    rw [←r.s_eq h.hz] at hs
    unfold Ge at hl
    unfold Eqv at hs
    rw [hs,WithTop.coe_le_coe] at hl
    have hc : m q (z^4)=0 := by
      by_contra hc
      linarith only [hl,(h.units hq hc).2,big_c hc,e_le q]
    rw [ite_eq_left hc,abs_zero]
  · obtain ⟨hc,hh⟩ := r.vu_pos h hv hq hu gt
    rw [ite_eq_right hc,abs_of_pos gt,hh]

theorem vu_unit (h : Input x z B) (hv : Place v q) (hq : q.Prime) (hc : m q (z^4)=0) :
    Eqv v r.U 0 := by
  obtain ⟨d,hd⟩ := Jet.finite v (r.nz h.hz)
  have hu := r.vu h hv hq hd
  rw [ite_eq_left hc,abs_eq_zero] at hu
  exact hu ▸ hd

theorem fourth (h : Input x z B) (hv : Place v q) (hu : Eqv v r.U 0)
    (hc : m q (z^4)=0) : Eqv v (r.U^4-1) (e q+m q B/2) := by
  rw [r.t_eq h.hz]
  simpa [hc] using (hv.two.mul (r.vt h hv)).mul (hu.pow 2)

theorem quarter (h : Input x z B) (hv : Place v 2) (hc : m 2 (z^4)=0) :
    Eqv v (1-r.U) (1/4) ∧ Eqv v (1+r.U) (1/4) := by
  have h2 : Eqv v 2 1 := hv.two
  have hf := r.fourth h hv (r.vu_unit h hv Nat.prime_two hc) hc
  rw [h.oddB,zero_div,add_zero,show e 2=1 from rfl,show 4=2*2 by decide,pow_mul] at hf
  have hu := (split_half h2 (by norm_num) hf).1
  have ht : Eqv v (r.U^2-1) (1/2) := by rw [←neg_sub];exact hu.neg
  have hs := split_half h2 (by norm_num) ht
  rwa [show (1:ℝ)/2/2=1/4 by norm_num] at hs

theorem height (h : Input x z B) (hv : Place v q) (hq : q.Prime)
    (hu : Eqv v r.U d) :
    Ge v r.X (d/2-m q (z^4)/8+e q/4) ∧ Ge v r.Y (d/2-m q (z^4)/8+e q/4) := by
  have hi := val_i v r.hi
  by_cases h₀ : q=2 ∧ m q (z^4)=0
  · obtain ⟨rfl,hc⟩ := h₀
    obtain ⟨hx,hy⟩ := r.quarter h hv hc
    rw [hu.unique (r.vu_unit h hv hq hc),hc,show e 2=1 from rfl]
    exact ⟨hx.ge.down (by norm_num),(hi.mul hy).ge.down (by norm_num)⟩
  have hh := r.vu h hv hq hu
  have ht : |d|=m q (z^4)/4-e q/2 := by
    split at hh
    · rename_i hc
      have h2 : q≠2 := fun hz => h₀ ⟨hz,hc⟩
      rw [hh,hc,e,ite_eq_right h2];norm_num
    · exact hh
  have h1 : d/2-m q (z^4)/8+e q/4≤0 := by linarith only [ht,le_abs_self d]
  have h2 : d/2-m q (z^4)/8+e q/4≤d := by linarith only [ht,neg_le_abs d]
  have h3 := (val_one v).ge.down h1
  have h4 := hu.ge.down h2
  exact ⟨h3.sub h4,by simpa [Y] using hi.ge.mul (h3.add h4)⟩

end Root
end FC.Fibre.Octic
#print axioms FC.Fibre.Octic.Root.height
