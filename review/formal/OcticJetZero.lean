import OcticJetDiff

/-! At weight zero a single formula handles both dyadic branches.
The factor of two in 2i/(1−T) is retained until the last step. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.Octic
open Jet

variable {K : Type} [Field K] {v : Val K} {x z B q : ℕ} {a c d t : ℝ} {u : K}

def Cert (v : Val K) (s : K) (c d : ℝ) := Ge v s c ∧
  ∀ {E : Type} [Field E] (j : Lift v E), Diff j s d

theorem Cert.neg (h : Cert v u 0 d) (hd : d≤0) : Cert v (-u) 0 d :=
  ⟨h.1.neg,fun j => (h.2 j).neg h.1 hd⟩

def loss (q z : ℕ) : ℝ :=
  if q=2 then (if m q (z^4)=0 then 3/2 else 1) else 0

theorem loss_nonneg (q z : ℕ) : 0≤loss q z := by unfold loss;split_ifs <;> norm_num

namespace Root
variable (r : Root K B z)

def Axis (v : Val K) (c d : ℝ) :=
  ∃ s : K, ((r.X≠0 ∧ s*r.X=r.Y) ∨ (r.Y≠0 ∧ s*r.Y=r.X)) ∧ Cert v s c d

def Slope (v : Val K) (c d : ℝ) :=
  ∃ s : K, r.X≠0 ∧ (s*r.X=r.X-r.Y ∨ s*r.X=r.X+r.Y) ∧ Cert v s c d

theorem axis_x (hv : Place v q) (hu : Ge v r.U 0) (hx : Eqv v r.X a)
    (ha : 0≤a) (he : a≤e q) (hd : d≤0) (ht : t≤ -e q) (ht' : t≤e q-2*a+d)
    (du : ∀ {E : Type} [Field E] (j : Lift v E), Diff j r.U d) :
    ∃ s : K, (r.X≠0 ∧ s*r.X=r.Y) ∧ Cert v s 0 t := by
  have hi := val_i v r.hi
  have hvq : Eqv v (2*r.i/r.X) (e q-a) := by simpa using (hv.two.mul hi).div hx
  have h0 : t≤0 := by linarith only [ht,e_nonneg q]
  have hq := hvq.ge.down (by linarith only [he] : 0≤e q-a)
  refine ⟨2*r.i/r.X-r.i,⟨hx.ne,?_⟩,hq.sub hi.ge,?_⟩
  · rw [sub_mul,div_mul_cancel₀ _ hx.ne]
    unfold X Y
    ring
  · intro E _ j
    have h₁ : t-(e q-a)≤0 := by linarith
    have l2 := (diff_two j).log hv.two
    have li := i_log hv j r.hi
    have ln : Log j (2*r.i) (t-(e q-a)) :=
      (l2.down (by linarith)).mul (li.down (by linarith)) hv.two.ne hi.ne h₁
    have dx : Diff j r.X d := ((diff_one j).down hd).sub (du j) (val_one v).ge hu hd
    have lq := ln.div ((dx.log hx).down (by linarith)) (mul_ne_zero hv.two.ne hi.ne) hx.ne h₁
    exact ((lq.diff hvq.ge).down (by linarith)).sub ((li.diff hi.ge).down (by linarith))
      hq hi.ge h0

theorem axis_complement (hv : Place v q) (h2 : q≠2) (hu : Eqv v r.U 0)
    (hx : ¬Eqv v r.X 0)
    (du : ∀ {E : Type} [Field E] (j : Lift v E), Diff j r.neg.U 0) : r.Axis v 0 0 := by
  have he : e q=0 := ite_eq_right h2
  have h2' : Eqv v 2 0 := by rw [←he];exact hv.two
  have hx' : Ge v r.X 0 := (val_one v).ge.sub hu.ge
  have hl : v 2<v r.X := lt_of_eq_of_lt h2' (lt_of_le_of_ne hx' (Ne.symm hx))
  have hnx : Eqv v r.neg.X 0 := by
    change Eqv v (1- -r.U) 0
    rw [show 1- -r.U=2-r.X by unfold X;ring]
    exact (v.map_sub_eq_of_lt_left hl).trans h2'
  obtain ⟨s,⟨hn,hs⟩,ht⟩ := r.neg.axis_x hv hu.neg.ge hnx le_rfl (e_nonneg q)
    le_rfl (by rw [he];norm_num : (0:ℝ)≤ -e q) (by rw [he];norm_num) du
  refine ⟨-s,Or.inr ⟨?_,?_⟩,ht.neg le_rfl⟩
  · refine mul_ne_zero (val_i v r.hi).ne ?_
    simpa only [neg,X,sub_neg_eq_add] using hn
  · dsimp only [neg,X,Y] at hs ⊢
    linear_combination -r.i*hs-(1-r.U)*r.hi

variable [CharZero K]

theorem axis_inv (hz : 0<z) (ht : t≤0) (hi : (r.inv hz).Axis v 0 t) :
    r.Axis v 0 t := by
  obtain ⟨s,hs,hd⟩ := hi
  have hx : (r.inv hz).X*r.U= -r.X := by
    change (1-r.U⁻¹)*r.U= -(1-r.U)
    field_simp [r.nz hz]
    ring
  have hy : (r.inv hz).Y*r.U=r.Y := by
    change r.i*(1+r.U⁻¹)*r.U=r.i*(1+r.U)
    field_simp [r.nz hz]
    ring
  refine ⟨-s,?_,hd.neg ht⟩
  rcases hs with ⟨hn,hs⟩|⟨hn,hs⟩
  · left
    have hn' := mul_ne_zero hn (r.nz hz)
    rw [hx,neg_ne_zero] at hn'
    have hh := congrArg (fun a => a*r.U) hs
    rw [mul_assoc,hx,hy,mul_neg,←neg_mul] at hh
    exact ⟨hn',hh⟩
  · right
    have hn' := mul_ne_zero hn (r.nz hz)
    rw [hy] at hn'
    have hh := congrArg (fun a => a*r.U) hs
    rw [mul_assoc,hy,hx] at hh
    exact ⟨hn',by rw [neg_mul,hh,neg_neg]⟩

theorem zero_unit (h : Input x z B) (hv : Place v q) (hq : q.Prime)
    (hc : m q (z^4)=0) (hb : m q B=0) :
    r.Axis v 0 (-(loss q z)) := by
  have hu := r.vu_unit h hv hq hc
  by_cases h2 : q=2
  · subst q
    have hx := (r.quarter h hv hc).1
    have du : ∀ {E : Type} [Field E] (j : Lift v E), Diff j r.U (-2) :=
      fun j => by simpa [e] using r.du_unit h hv hq j hc (Or.inl hb)
    obtain ⟨s,hs,ht⟩ := r.axis_x hv hu.ge hx (by norm_num) (by norm_num [e])
      (by norm_num) (by norm_num [loss,e,hc] : -(loss 2 z)≤ -e 2) (by norm_num [loss,e,hc]) du
    exact ⟨s,Or.inl hs,ht⟩
  · simp only [loss,h2,ite_false,neg_zero]
    by_cases hx : Eqv v r.X 0
    · have du : ∀ {E : Type} [Field E] (j : Lift v E), Diff j r.U 0 :=
        fun j => by simpa [e,h2] using r.du_unit h hv hq j hc (Or.inl hb)
      obtain ⟨s,hs,ht⟩ := r.axis_x hv hu.ge hx le_rfl (e_nonneg q) le_rfl
        (by simp [e,h2] : (0:ℝ)≤ -e q) (by simp [e,h2]) du
      exact ⟨s,Or.inl hs,ht⟩
    · exact r.axis_complement hv h2 hu hx
        (fun j => by simpa [e,h2] using r.neg.du_unit h hv hq j hc (Or.inl hb))

theorem zero_pos (h : Input x z B) (hv : Place v q) (hq : q.Prime)
    (hu : Eqv v r.U d) (hd : 0<d) :
    r.Axis v 0 (-(loss q z)) := by
  obtain ⟨hc,he⟩ := r.vu_pos h hv hq hu hd
  have hh : loss q z=e q := by simp only [loss,e,ite_eq_right hc]
  have hx : Eqv v r.X 0 := hu.ge.one_sub hd
  have du : ∀ {E : Type} [Field E] (j : Lift v E), Diff j r.U (min 0 (d-1-e q)) :=
    fun j => (r.du_pos h hv hq j hu hd).down (min_le_right _ _)
  have ht : -(loss q z)≤e q-2*0+min 0 (d-1-e q) := by
    rw [hh,←sub_le_iff_le_add']
    exact le_min (by linarith only [e_nonneg q]) (by linarith only [he,big_c hc,e_nonneg q])
  obtain ⟨s,hs,hs'⟩ := r.axis_x hv (hu.ge.down hd.le) hx le_rfl (e_nonneg q)
    (min_le_left _ _) (by rw [hh] : -(loss q z)≤ -e q) ht du
  exact ⟨s,Or.inl hs,hs'⟩

theorem zero (h : Input x z B) (hv : Place v q) (hq : q.Prime) (hb : m q B=0) :
    r.Axis v 0 (-(loss q z)) := by
  obtain ⟨d,hd⟩ := Jet.finite v (r.nz h.hz)
  rcases lt_trichotomy d 0 with lt|eq|gt
  · exact r.axis_inv h.hz (neg_nonpos.mpr (loss_nonneg q z))
      ((r.inv h.hz).zero_pos h hv hq hd.inv (neg_pos.mpr lt))
  · subst d
    have hu := r.vu h hv hq hd
    have hc : m q (z^4)=0 := by
      by_contra hc
      rw [ite_eq_right hc,abs_zero] at hu
      linarith only [hu,big_c hc,e_le q]
    exact r.zero_unit h hv hq hc hb
  · exact r.zero_pos h hv hq hd gt

end Root
end FC.Fibre.Octic
#print axioms FC.Fibre.Octic.Root.zero
