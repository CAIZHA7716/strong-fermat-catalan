import SixJetOrder

/-! First-coefficient bounds at all places. The argument for a deep
factor of B avoids a tameness hypothesis at two by recovering the shallow
factor's logarithmic coefficient from the sum and the product. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.Six
open Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {a b B C q n : ℕ} {x y z : K} {d t m₀ c h : ℝ}

theorem shallow (hx : Eqv v x d) (hy : Eqv v y t)
    (hd : 0≤d) (hd' : d≤1) (ht : d<t)
    (hm : Log j (x*y) (-1)) (ha : Diff j (x+y) 0) :
    Log j x (-1) ∧ Log j y (-1) := by
  have hl : Log j x (-1) := by
    apply Ge.force
    intro r hr hh
    have hk : Log j x r := hh
    have h₁ := (hm.down hr.le).cancel hk hx.ne hy.ne (by linarith)
    let s := min 0 (t+r)
    have hs : s≤0 := min_le_left _ _
    have h₂ := (h₁.diff hy.ge).down (show s≤t+r from min_le_right _ _)
    have hy' := hy.ge.down (show 0≤t by linarith)
    have h₃ := (ha.down hs).sub h₂ ((hx.ge.down hd).add hy') hy' hs
    rw [add_sub_cancel_right] at h₃
    refine ⟨s-d,?_,h₃.log hx⟩
    rw [lt_sub_iff_add_lt]
    exact lt_min (by linarith) (by linarith)
  exact ⟨hl,hm.cancel hl hx.ne hy.ne (by norm_num)⟩

theorem deep_chart [CharZero K] (hv : Normal v q) (hq : q.Prime)
    (j : Lift v E) {w : K} (hz : Eisen z w)
    (hx : Eqv v x (m₀-e₂ q)) (hy : Eqv v y (e₂ q)) (hm : 3≤m₀)
    (hl : Log j (x*y) (-1)) (ha : Diff j (x+y) 0)
    {u : K} (hu : u^3=x/y) :
    InChart j z w u (2*e₂ q/3+e₃ q/2) := by
  obtain ⟨he,he'⟩ := e2bounds q
  rw [mul_comm] at hl
  rw [add_comm] at ha
  obtain ⟨hy',hx'⟩ := shallow hy hx he he' (by linarith) hl ha
  have hu' : Eqv v (u^3) (m₀-e₂ q-e₂ q) := by rw [hu];exact hx.div hy
  have hu'' := hu'.root (by decide)
  rw [Nat.cast_ofNat] at hu''
  have hk : Log j (u^3) (-1) := by
    rw [hu]
    exact hx'.div hy' hx.ne hy.ne (by norm_num)
  have hu₃ := hk.root hu''.ne (v3n hv) (by norm_num)
  apply chart_pos (normal_at hv) (rational_law j hv hq) hz hu'' (by linarith) hu₃
  · change e₃ q/2≤_
    linarith
  · change _≤e₃ q/2+_
    linarith

namespace Root
variable (r : Root K a C)

theorem sum_diff (j : Lift v E) : Diff j (r.X+r.Y) 0 := by
  rw [show r.X+r.Y=(a:K)+a by unfold X Y;ring]
  obtain ⟨h,h'⟩ := diff_nat j a
  exact h.add h h' h' le_rfl

theorem when_B [CharZero K] (hp : Input a B C) (hv : Normal v q) (hq : q.Prime)
    (j : Lift v E) (hc : m q C=0) (hb : 3≤m q B) :
    InChart j r.z (r.z^2) r.U (2*e₂ q/3+e₃ q/2) := by
  have hl := r.log_prod hp hv hq j
  have ha := r.sum_diff j
  rcases r.separated hp hv hc hb with ⟨hx,hy⟩|⟨hy,hx⟩
  · exact deep_chart hv hq j (eisen r.hz) hx hy hb hl ha r.cube_eq
  · rw [mul_comm] at hl
    rw [add_comm] at ha
    have hi : (r.U⁻¹)^3 = r.Y/r.X := by rw [inv_pow,r.cube_eq,inv_div]
    exact (deep_chart hv hq j (eisen r.hz).flip hy hx hb hl ha hi).reverse
      (r.Uval hx hy).ne

theorem when_unit [CharZero K] (hp : Input a B C) (hv : Normal v q) (hq : q.Prime)
    (j : Lift v E) (hc : m q C=0) (hb : m q B=0) :
    InChart j r.z (r.z^2) r.U (e₃ q/2) := by
  obtain ⟨hx,hy⟩ := r.units hp hv hb
  have hu : Eqv v r.U 0 := by simpa using r.Uval hx hy
  have hy₀ : Eqv v r.y 0 := by simpa only [hc,zero_div] using r.yval hp hv
  have hyy : Log j (r.y^2) 0 := by
    rw [r.hy]
    have h₁ := val_nat hv hp.hp.2.2.1
    rw [hc] at h₁
    simpa using (diff_nat j C).1.log h₁
  have h₂ := (e2bounds q).1
  have hy' : Diff j r.y (-e₂ q) := by
    simpa only [zero_sub,zero_add] using (hyy.root hy₀.ne (v2n hv) le_rfl).diff hy₀.ge
  have hY : Diff j r.Y (-e₂ q) :=
    ((diff_nat j a).1.down (neg_nonpos.mpr h₂)).sub hy' (diff_nat j a).2
      hy₀.ge (neg_nonpos.mpr h₂)
  have hD := hy'.unitDiv hY hy₀.ge hy (neg_nonpos.mpr h₂)
  have hv' := hy₀.div hy
  rw [sub_zero] at hv'
  have hD' := (diff_two j).prod hD (v2 hv).ge hv'.ge h₂ le_rfl
    (show (0:ℝ)≤0 from le_rfl) (by norm_num) (by linarith)
  rw [←mul_div_assoc,←r.offset hy.ne] at hD'
  have hoff : Eqv v (r.U^3-1) (e₂ q) := by
    rw [r.offset hy.ne]
    simpa only [add_zero,sub_zero] using ((v2 hv).mul hy₀).div hy
  have hd := hD'.add (diff_one j) (hoff.ge.down h₂) (val_one v).ge le_rfl
  rw [sub_add_cancel] at hd
  have hu₃ : Eqv v (r.U^3) 0 := by simpa using hu.pow 3
  have hl : Log j (r.U^3) 0 := by simpa using hd.log hu₃
  have hs := (hl.root hu.ne (v3n hv) le_rfl).diff hu.ge
  apply chart_of_diff (normal_at hv) (rational_law j hv hq) (eisen r.hz) hu.ge _ hs
  · exact le_rfl
  · change _≤e₃ q/2+_
    linarith
  intro hq'
  subst q
  have hs' := (val_one v).ge.sub hu.ge
  by_contra hnot
  obtain ⟨u,hu',hk⟩ := Eqv.of_ge hs' hnot
  have hq2 := (hu.pow 2).ge.down (show (0:ℝ)≤(2:ℕ)*((0:ℝ)) by norm_num)
  have hw := hk.mul ((hq2.add hu.ge).add (val_one v).ge)
  rw [show (1-r.U)*(r.U^2+r.U+1)= -(r.U^3-1) by ring] at hw
  have hh := val_nonneg hoff.neg hw
  norm_num [e₂] at hh
  linarith

theorem when_C [CharZero K] (hp : Input a B C) (hv : Normal v q) (hq : q.Prime)
    (j : Lift v E) (hc : 17≤m q C) :
    (if q=3 then (1:ℝ)/2 else 0) ≤ r.row v ∧
    Located j r.z r.U false (m q C/2+e₂ q-3*e₃ q/2) (m q C/2-1-3*e₃ q/2) := by
  have hb := hp.other hq (show m q C≠0 by linarith)
  obtain ⟨_,hy⟩ := r.units hp hv hb
  obtain ⟨he,he'⟩ := e2bounds q
  have hx := r.yval hp hv
  have h₂ : Log j (r.y^2) (-1) := by
    rw [r.hy];exact Gauss.Jets.nlog j hv hq C hp.hp.2.2.1
  have hx' := h₂.root hx.ne (v2n hv) (by norm_num)
  have hreg : Diff j r.Y 0 :=
    (diff_nat j a).1.sub ((hx'.diff hx.ge).down (by linarith))
      (diff_nat j a).2 (r.yge hp hv) le_rfl
  have h2 : Log j 2 (-1-e₂ q) := (diff_two j).log (v2 hv) |>.down (by linarith)
  have hoff : Eqv v (r.U^3-1) (m q C/2+e₂ q) := by
    rw [r.offset hy.ne,add_comm]
    simpa only [sub_zero] using ((v2 hv).mul hx).div hy
  have hl : Log j (r.U^3-1) (-1-e₂ q) := by
    rw [r.offset hy.ne]
    exact (h2.mul hx' (v2 hv).ne hx.ne (by linarith)).div
      ((hreg.log hy).down (by linarith)) (mul_ne_zero (v2 hv).ne hx.ne) hy.ne (by linarith)
  by_cases hq3 : q=3
  · subst q
    refine ⟨r.row_three hp hv hb (by linarith : 2≤m 3 C/2+e₂ 3) hoff,?_⟩
    have ht := flag_three (l:=false) j hv r.hz (by linarith : 2≤m 3 C/2+e₂ 3) hoff
      (by simpa [e₂,eps] using hl)
    norm_num [Located,e₂,e₃] at ht ⊢
    rw [show m 3 C/2-1-3/2=m 3 C/2-3/2-1 by ring]
    exact ht
  · rw [ite_eq_right hq3]
    refine ⟨r.row_nonneg hp hv,?_⟩
    have ht := flag_other_at (l:=false) j hv hq3 r.hz
      (show 1≤1+e₂ q by linarith) (show 1+e₂ q≤m q C/2+e₂ q by linarith) hoff
      (by rw [neg_add'];exact hl)
    convert ht using 1
    all_goals norm_num [e₃,hq3]

end Root
end FC.Fibre.Six
#print axioms FC.Fibre.Six.Root.when_unit
#print axioms FC.Fibre.Six.Root.when_B
#print axioms FC.Fibre.Six.Root.when_C
