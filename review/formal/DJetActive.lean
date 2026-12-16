import DJetIdle

/-! Use U³−1 and U³+1 with the same denominator c−b, avoiding a
second calculation for the long flag. Both square roots can be
ramified at two. Their first coefficients suffice for this bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.D
open Jet Six

variable {K E : Type} [Field K] [Field E] {v : Val K} {A B C q : ℕ} {l : Bool}

def depth (q : ℕ) (a : ℝ) (l : Bool) :=
  if q=3 then a/2-3/2+(if l then 1 else 0) else e₂ q+a/2

def slope (q : ℕ) (a : ℝ) (l : Bool) := depth q a l-(1+e₂ q)

theorem Input.disjoint (h : D.Input A B C) (hq : q.Prime) (hm : m q (side B C l)≠0) :
    m q A=0 := by
  cases l
  · exact other hq (by rw [Nat.gcd_comm];exact h.hp.2.2.2.1) hm
  · exact other hq (by rw [Nat.gcd_comm];exact h.hp.2.2.2.2.1) hm

namespace Root
variable (r : D.Root K B C)

theorem gap (h : D.Input A B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E)
    (hm : m q (side B C l)≠0) :
    Eqv v (r.U^3-eps l) (e₂ q+m q (side B C l)/2) ∧
    Log j (r.U^3-eps l) (-(1+e₂ q)) := by
  have hy := (r.units h hv (h.disjoint hq hm)).2
  have hx := square_order hv (h.measured_pos l) (r.sq l)
  have hh : Log j ((r.chosen l)^2) (-1) := by
    rw [r.sq]
    exact Gauss.Jets.nlog j hv hq _ (h.measured_pos l)
  have hk := (e2bounds q).1
  have ht : Log j (r.chosen l) (-(1+e₂ q)) :=
    (hh.root hx.ne (v2n hv) (by norm_num)).down (by linarith)
  have h₂ : Log j 2 (-(1+e₂ q)) := ((diff_two j).log (v2 hv)).down (by linarith)
  have hd : Log j r.Y (-(1+e₂ q)) := ((r.diff h hv hq j).2.log hy).down (by linarith)
  rw [r.offset l hy.ne]
  exact ⟨by simpa using ((v2 hv).mul hx).div hy,
    (h₂.mul ht (v2 hv).ne hx.ne (by linarith)).div hd
      (mul_ne_zero (v2 hv).ne hx.ne) hy.ne (by linarith)⟩

theorem active [CharZero K] (h : D.Input A B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E)
    (hm : m q (side B C l)≠0) :
    feeAt (e₃ q) l ≤ r.row v ∧
      Located j r.z r.U l (depth q (m q (side B C l)) l) (slope q (m q (side B C l)) l) := by
  obtain ⟨hc,hd⟩ := r.gap h hv hq j hm
  obtain ⟨h₁,h₂⟩ := age (h.measured q l) hm
  have hn := r.row_nonneg h hv
  by_cases h₃ : q=3
  · subst q
    have h₅ : 5≤m 3 (side B C l) := h₂.resolve_left (by omega)
    norm_num [e₂] at hc hd
    constructor
    · cases l
      · obtain ⟨hx,hy⟩ := r.units h hv (h.disjoint hq hm)
        rw [r.row_eq hv hx hy,min_self,zero_div,zero_add]
        exact short_extra (normal_at hv) r.hz (by linarith : 2≤m 3 (side B C false)/2) hc
      · exact hn
    · simpa [depth,slope,e₂,Located] using flag_three j hv r.hz (by linarith) hc hd
  · have h₀ := (e2bounds q).1
    refine ⟨by simpa [feeAt,e₃,h₃] using hn,?_⟩
    simpa only [slope,depth,h₃,ite_false] using
      flag_other_at j hv h₃ r.hz (show 1≤1+e₂ q by linarith) (by linarith) hc hd

end Root
end FC.Fibre.D
#print axioms FC.Fibre.D.Root.active
