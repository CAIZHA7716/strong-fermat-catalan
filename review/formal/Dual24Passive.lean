import Dual24Profile
import MarkedChoice
import Dual24Zero
import Dual24Local
import Dual24Finite

/-! Zero tests, with both the per-mark correction and the polynomial
content kept in the same normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Thirteen.Dual
open Jet Fibre Refined Real

variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {z w x y : K} {q m : ℕ} {d g S : ℝ} {P : Choice.Menu}

theorem zero_two (h : Marked.Reading spectrum j y 2 0 S g) (hy : Ge v y 0)
    (hd : Diff j y (-d)) (hh : 3/2≤d) : debitTwo d/(57/44)≤g := by
  obtain ⟨A,ra,da,p,r,t,hq,hv,hY,hD,ht,ha⟩ := h
  have hy' : Ge j.w r.Y 0 := hY.symm ▸ hy.map j
  have hd' : Ge j.w r.D (-d) := hD.symm ▸ (show Ge j.w (j.φ y*j.L y) (-d) from hd)
  have hb := amount_two hq hv ht hy' hd' hh
  rw [mul_zero,sub_zero,mass] at ha
  exact (div_le_div_of_nonneg_right hb (by norm_num)).trans ha

theorem zero_three (h : Marked.Reading spectrum j y 3 0 S g) (hy : Ge v y (1/2))
    (hd : Diff j y (-(1/2))) : -0.1696≤g := by
  obtain ⟨A,ra,da,p,r,t,hq,hv,hY,hD,ht,ha⟩ := h
  have hy' : Ge j.w r.Y (1/2) := hY.symm ▸ hy.map j
  have hd' : Ge j.w r.D (-(1/2)) :=
    hD.symm ▸ (show Ge j.w (j.φ y*j.L y) (-(1/2)) from hd)
  have hb := amount_three hq hv ht hy' hd'
  rw [mul_zero,sub_zero,mass] at ha
  exact le_trans (by norm_num [debitThree] : (-0.1696:ℝ)≤debitThree/(57/44))
    ((div_le_div_of_nonneg_right hb (by norm_num)).trans ha)

theorem idle_two (h : Marked.Joint spectrum j 2 z w x P g)
    (hc : InChart j z w x (Dual24Local.lossTwo m)) :
    -0.3741 ≤ g+credit 2 m := by
  by_cases hm : m=0
  · subst m
    obtain ⟨y,hy,hv,hd⟩ := hc
    have hi := zero_two (d:=3/2) (h.neutral _ hy hv) hv hd le_rfl
    norm_num [debitTwo,credit] at hi ⊢
    linarith
  have hl : Dual24Local.lossTwo m≤5/3 := by
    unfold Dual24Local.lossTwo
    rw [ite_eq_right hm]
    split <;> norm_num
  obtain ⟨y,hy,hv,hd⟩ := hc.down hl
  have hi := zero_two (h.neutral _ hy hv) hv hd (by norm_num)
  norm_num [debitTwo,credit,hm] at hi ⊢
  linarith

theorem idle_three (h : Marked.Joint spectrum j 3 z w x P g) (hp : P true 0)
    (hc : ∃ y, Flag z x true y ∧ Ge v y (1/2) ∧ Diff j y (-(1/2))) :
    -0.1696 ≤ g := by
  obtain ⟨y,hy,hv,hd⟩ := hc
  exact zero_three (h.active hy (hv.down (by norm_num)) le_rfl hp) hv hd

theorem inner_band : Zero.Band spectrum (11/10) (11/4) := by
  intro x hx
  norm_num [Zero.orderAt,spectrum]
  grind

theorem idle_large (h : Marked.Joint spectrum j q z w x P g)
    (hp : Nat.Prime q) (hq : 5≤q) (hc : InChart j z w x 0) : 0 ≤ g := by
  obtain ⟨y,hy,hv,hd⟩ := hc
  have a := (h.columns supported).neutral hp supported y hy hv _ le_rfl hd
  have h₅ : (5:ℝ)≤q := by exact_mod_cast hq
  have b := Zero.band_estimate (by linarith : (2:ℝ)≤q) le_rfl
    (by norm_num) (by norm_num) (by linarith)
    (fun _ hz => Positive.outside supported (Or.inr (h₅.trans hz))) inner_band a
  simpa using b

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.idle_two
#print axioms FC.Thirteen.Dual.idle_three
#print axioms FC.Thirteen.Dual.idle_large
