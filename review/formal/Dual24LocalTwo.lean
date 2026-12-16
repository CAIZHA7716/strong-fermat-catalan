import Dual24LocalGap

/-! Zero-weight dyadic charts on the dual cover. In the first case
X = 1 − 2/(T+1) avoids a spurious quarter-unit loss. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Dual24Local
open Jet
variable {K E : Type} [Field K] [Field E] [CharZero K]
    {v : Val K} {j : Lift v E} {T U J z w : K} {m h : ℝ}

theorem dyadic_zero_U (s : Scale v 1 0) (r : RationalLaw j)
    (hf : Poles.fibre (T^2) J) (hX : U^3*(T+1)=T-1) (hj : Eqv v J 0)
    (ha : Eqv v (1-J) (2*h)) (hh : 1≤h) (hl : Log j (1-J) 0) :
    Eqv v U 0 ∧ Eqv v (1-U^3) (1/4) ∧ Diff j U (-(3/2)) := by
  have ht := (fibre_unit s hf hj le_rfl).unit_root (by decide)
  have hw := dyadic_centre s hf hj le_rfl (by norm_num)
  have hv := (sign_shallow hw s.two (by norm_num)).2
  have hd := dyadic_zero_T s r hf hj ha hh hl
  have hd' := hd.add ((diff_one j).down (by norm_num)) ht.ge (val_one v).ge (by norm_num)
  have h₂ : Log j 2 (-(7/4)) := ((diff_two j).log s.two).down (by norm_num)
  have hh' := h₂.div ((hd'.log hv).down (by norm_num)) s.two.ne hv.ne (by norm_num)
  have he : 1-U^3=2/(T+1) := by
    apply (eq_div_iff hv.ne).mpr
    linear_combination -hX
  have hz : Eqv v (1-U^3) (1/4) := by rw [he];exact (s.two.div hv).shift (by norm_num)
  rw [← he] at hh'
  have hu : Eqv v (U^3) 0 := by simpa using hz.ge.one_sub (by norm_num)
  have hd₁ := ((diff_one j).down (show -(3/2:ℝ)≤0 by norm_num)).sub
    ((hh'.diff hz.ge).down (by norm_num)) (val_one v).ge (hz.ge.down (by norm_num)) (by norm_num)
  rw [sub_sub_cancel] at hd₁
  exact ⟨hu.unit_root (by decide),hz,
    hd₁.pull_unit hu (by simpa using s.three) (by decide) (by norm_num)⟩

theorem dyadic_three_U (s : Scale v 1 0) (r : RationalLaw j)
    (hf : Poles.fibre (T^2) J) (hX : U^3*(T+1)=T-1)
    (hj : Eqv v J 3) (hl : Log j J (-1)) :
    (Eqv v U (1/12) ∧ Log j U (-(7/4))) ∨
    (Eqv v U⁻¹ (1/12) ∧ Log j U⁻¹ (-(7/4))) := by
  have ht := (fibre_unit s hf hj (by norm_num)).unit_root (by decide)
  have hw := dyadic_centre s hf hj (by norm_num) (by norm_num)
  have hd := dyadic_three_T s r hf hj hl
  have hm := hd.sub ((diff_one j).down (by norm_num)) ht.ge (val_one v).ge (by norm_num)
  have hp := hd.add ((diff_one j).down (by norm_num)) ht.ge (val_one v).ge (by norm_num)
  rcases sign_deep hw s.two (by norm_num) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have h := cubic_ratio (h:=-(7/4)) hX h₁ h₂ ((hm.log h₁).down (by norm_num))
      ((hp.log h₂).down (by norm_num)) (by norm_num) s.three
    exact Or.inl ⟨h.1.shift (by norm_num),h.2.down (by norm_num)⟩
  have h := cubic_ratio (h:=-(7/4)) hX h₁ h₂ ((hm.log h₁).down (by norm_num))
    ((hp.log h₂).down (by norm_num)) (by norm_num) s.three
  exact Or.inr ⟨h.1.inv.shift (by norm_num),(h.2.inv h.1.ne (by norm_num)).down (by norm_num)⟩

theorem dyadic_deep_U (s : Scale v 1 0) (r : RationalLaw j)
    (hf : Poles.fibre (T^2) J) (hX : U^3*(T+1)=T-1)
    (hj : Eqv v J m) (hm : m=6 ∨ 9≤m) (hl : Log j J (-1)) :
    ∃ d, 3≤d ∧ Eqv v (T^2-1) d ∧
      ((Eqv v U ((d-2)/3) ∧ Log j U (-1)) ∨
       (Eqv v U⁻¹ ((d-2)/3) ∧ Log j U⁻¹ (-1))) := by
  obtain ⟨d,_,hd,_,he,_⟩ := deep_two_orders s hf hj hm
  have h₀ : 3≤d := by rcases he with h|h <;> rcases hm with h'|h' <;> linarith
  refine ⟨d,h₀,hd,?_⟩
  simpa using deep_cubic s r hX hd (by linarith) (deep_two s r hf hj hm hl)

theorem two_zero (s : Scale v 1 0) (r : RationalLaw j) (p : Eisen z w)
    (hf : Poles.fibre (T^2) J) (hX : U^3*(T+1)=T-1) (hj : Eqv v J 0)
    (ha : Eqv v (1-J) (2*h)) (hh : 1≤h) (hl : Log j (1-J) 0) :
    InChart j z w U (3/2) := by
  obtain ⟨hu,_,hd⟩ := dyadic_zero_U s r hf hX hj ha hh hl
  exact chart_of_diff (q:=2) s r p hu.ge (by norm_num) hd (by norm_num) (by norm_num)

theorem two_three (s : Scale v 1 0) (r : RationalLaw j) (p : Eisen z w)
    (hf : Poles.fibre (T^2) J) (hX : U^3*(T+1)=T-1)
    (hj : Eqv v J 3) (hl : Log j J (-1)) : InChart j z w U (5/3) := by
  rcases dyadic_three_U s r hf hX hj hl with ⟨hu,hd⟩|⟨hu,hd⟩
  · exact chart_pos (q:=2) s r p hu (by norm_num) hd (by norm_num) (by norm_num)
  exact (chart_pos (q:=2) (h:=5/3) s r p.flip hu (by norm_num) hd (by norm_num)
    (by norm_num)).reverse (by simpa using hu.inv.ne)

theorem two_deep (s : Scale v 1 0) (r : RationalLaw j) (p : Eisen z w)
    (hf : Poles.fibre (T^2) J) (hX : U^3*(T+1)=T-1)
    (hj : Eqv v J m) (hm : m=6 ∨ 9≤m) (hl : Log j J (-1)) :
    InChart j z w U (2/3) := by
  obtain ⟨d,hd,_,h⟩ := dyadic_deep_U s r hf hX hj hm hl
  rcases h with ⟨hu,hl⟩|⟨hu,hl⟩
  · exact chart_pos (q:=2) s r p hu (by linarith) hl (by norm_num) (by norm_num;linarith)
  exact (chart_pos (q:=2) (h:=2/3) s r p.flip hu (by linarith) hl (by norm_num)
    (by norm_num;linarith)).reverse (by simpa using hu.inv.ne)

end FC.Dual24Local
#print axioms FC.Dual24Local.two_zero
#print axioms FC.Dual24Local.two_three
#print axioms FC.Dual24Local.two_deep
