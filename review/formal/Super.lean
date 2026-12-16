import Price
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FC.Gain
open Real MeasureTheory intervalIntegral

theorem min_pair (a b p q : ℝ) {t : ℝ} (h : 0≤t) :
    min a b + t*min p q ≤ min (a+t*p) (b+t*q) :=
  le_min (add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_left (min_le_left _ _) h))
    (add_le_add (min_le_right _ _) (mul_le_mul_of_nonneg_left (min_le_right _ _) h))

theorem super₁ (c u e v x : ℝ) {t : ℝ} (h : 0≤t) :
    I₁ c u x+t*I₁ e v x ≤ I₁ (c+t*e) (u+t*v) x := by
  unfold I₁
  apply (min_pair _ _ _ _ h).trans
  ring_nf
  exact le_rfl

theorem super₂ (c d u e r v x : ℝ) {t : ℝ} (h : 0≤t) :
    I₂ c d u x+t*I₂ e r v x ≤ I₂ (c+t*e) (d+t*r) (u+t*v) x := by
  unfold I₂
  apply (min_pair _ _ _ _ h).trans
  apply min_le_min
  · exact le_of_eq (by ring)
  apply (min_pair _ _ _ _ h).trans
  exact min_le_min le_rfl (le_of_eq (by ring))

theorem cont1 (c u : ℝ) : Continuous (I₁ c u) := by
  unfold I₁
  fun_prop

theorem super_int {a b t : ℝ} (ha : 0<a) (hab : a≤b) {F G H : ℝ → ℝ}
    (hf : Continuous F) (hg : Continuous G) (hh : Continuous H)
    (h : ∀ x, F x + t * G x ≤ H x) :
    (∫ x in a..b, F x/x^2) + t*(∫ x in a..b, G x/x^2) ≤
      ∫ x in a..b, H x/x^2 := by
  have fi := weighted_int ha hab hf
  have gi := (weighted_int ha hab hg).const_mul t
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add fi gi]
  apply intervalIntegral.integral_mono_on hab (fi.add gi) (weighted_int ha hab hh)
  intro x _
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (h x) (sq_nonneg x)

theorem super_piece {I : Segment} (hi : 0<I.1 ∧ I.1≤I.2.1)
    (c d u e r v : ℝ) {t : ℝ} (h : 0≤t) :
    piece c d u I + t*piece e r v I ≤ piece (c+t*e) (d+t*r) (u+t*v) I := by
  have ha : 0<(I.1:ℝ) := by exact_mod_cast hi.1
  have hab : (I.1:ℝ)≤I.2.1 := by exact_mod_cast hi.2
  unfold piece
  split
  · exact super_int ha hab (cont2 ..) (cont2 ..) (cont2 ..) (fun x => super₂ _ _ _ _ _ _ x h)
  · exact super_int ha hab (cont1 ..) (cont1 ..) (cont1 ..) (fun x => super₁ _ _ _ _ x h)

theorem super_area {P : Profile} (hp : Admissible P)
    (c d u e r v : ℝ) {t : ℝ} (h : 0≤t) :
    area P c d u + t*area P e r v ≤ area P (c+t*e) (d+t*r) (u+t*v) := by
  unfold area
  induction P with
  | nil => simp
  | cons I P ih =>
    have a := super_piece (I:=I) (hp I (by simp)) c d u e r v h
    have b := ih (fun J hJ => hp J (List.mem_cons_of_mem _ hJ))
    simp only [List.map_cons,List.sum_cons,mul_add]
    rw [add_add_add_comm]
    exact add_le_add a b

theorem super_paid {P : Profile} (hp : Admissible P) (hm : 0≤mass P)
    (c d u e r v flag : ℝ) {t : ℝ} (h : 0≤t) :
    paid P c d u flag + t*paid P e r v flag ≤ paid P (c+t*e) (d+t*r) (u+t*v) flag := by
  unfold paid
  rw [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hm)
  linarith only [super_area hp c d u e r v h]

/-- Add any nonnegative multiple of an increment. Zero weights on a
base segment require nonnegative derivative depth. -/
theorem line_integral {P : Profile} (hp : Admissible P) (hm : 0≤mass P)
    {c d u e r v flag : ℚ} (hd : d≤c) (hu : 0≤u) (hz : u=0 → 0≤d)
    (hr : r≤e) (hv : 0<v) (hf : 0<flag) {t : ℝ} (h : 0≤t) :
    value (charge P c d u flag) + t*value (charge P e r v flag) ≤
      paid P (c+t*e) (d+t*r) (u+t*v) flag := by
  rw [value_integral P hp hd hu hf hz,
    value_integral P hp hr hv.le hf (fun h0 => False.elim (hv.ne' h0))]
  exact super_paid hp hm _ _ _ _ _ _ _ h

end FC.Gain
#print axioms FC.Gain.line_integral
