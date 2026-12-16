import ThirteenChoice
import ZeroGainGood

/-! At 3 the unshifted quotient of coordinates is close to one.
Use the integral change of basis 1-y even when its weight is zero.
The weight-zero reading at a prime ≥5 uses just the inner band. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Thirteen
open Jet Fibre
variable {K E : Type} [Field K] [Field E] {ν : Val K} {j : Lift ν E}
    {z w x y : K} {q m : ℕ} {d g : ℝ}

def Near (ν : Val K) (z w x : K) :=
  1-x≠0 ∧ ∃ y, y*(1-x)=z-w*x ∧ Ge ν (1-y) (1/2)

theorem near_of_unit [CharZero K] (s : Scale ν 0 1) (p : Eisen z w)
    (hx : Ge ν x 0) (hu : Eqv ν (1-x) 0) : Near ν z w x := by
  let y := (z-w*x)/(1-x)
  have hy : y*(1-x)=z-w*x := div_mul_cancel₀ _ hu.ne
  have ht := third_gap s p.canonical.1
  have hw : Ge ν (1-w) (1/2) := by rw [p.canonical.2];exact ht.2.ge
  have hm := ht.1.ge.sub ((hw.mul hx).down (by norm_num))
  rw [show 1-z-(1-w)*x=(1-x)*(1-y) by linear_combination hy] at hm
  exact ⟨hu.ne,y,hy,(hm.cancel hu).down (by norm_num)⟩

theorem Near.reverse (h : Near ν w z x⁻¹) (hx : x≠0) : Near ν z w x := by
  obtain ⟨hn,y,hy,hg⟩ := h
  refine ⟨?_,y,?_,hg⟩
  · intro he
    rw [← sub_eq_zero.mp he,inv_one,sub_self] at hn
    exact hn rfl
  · field_simp at hy
    linear_combination -hy

theorem Near.located [CharZero K] (h : Near ν z w x) (p : Eisen z w)
    (hc : InChart j z w x d) (hd : 0≤d) :
    ∃ y, Flag z x true y ∧ Ge ν y (1/2) ∧ Diff j y (-d) := by
  obtain ⟨hn,y,hy,hg⟩ := h
  have hyu : Eqv ν y 0 := by
    simpa only [sub_sub_cancel] using hg.one_sub (by norm_num)
  have hdy : Diff j y (-d) := by
    obtain ⟨b,hb,hv,db⟩ := hc
    rcases hb with hb|hb
    · rw [mul_right_cancel₀ hn (hy.trans hb.symm)]
      exact db
    · rw [← hy,← mul_assoc] at hb
      have hb' : b*y=1 := mul_right_cancel₀ hn (hb.trans (one_mul _).symm)
      have hu : Eqv ν b 0 := hv.unit_of_mul hyu.ge (by rw [hb'];exact val_one _)
      have he : y=b⁻¹ := by rw [← one_div,eq_div_iff hu.ne,mul_comm,hb']
      rw [he]
      exact db.unitInv hu (by linarith)
  refine ⟨1-y,?_,hg,((diff_one j).down (neg_nonpos.mpr hd)).sub hdy
    (val_one ν).ge hyu.ge (neg_nonpos.mpr hd)⟩
  rw [p.canonical.2] at hy
  exact Or.inr (Or.inl ⟨hn,by rw [sub_mul,hy]⟩)

theorem Reading.free {S : ℝ} (h : Reading j y q 0 S g) : Reading j y q 0 0 g := by
  obtain ⟨A,ra,da,p,r,t,hq,hv,hY,hD,ht,ha⟩ := h
  exact Reading.of_chart hq hv hY hD ht (by simpa only [mul_zero] using ha)

theorem Joint.near [CharZero K] (h : Joint j 3 z w x (menu m) g)
    (p : Eisen z w) (hnear : Near ν z w x) (hc : InChart j z w x d) (hd : 0≤d) :
    ∃ y, Reading j y 3 0 0 g ∧ Ge ν y (1/2) ∧ Diff j y (-d) := by
  obtain ⟨y,hy,hv,hy'⟩ := hnear.located p hc hd
  have hr := h.active (r:=0) hy (hv.down (by norm_num)) le_rfl
    (by unfold menu; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  exact ⟨y,hr.free,hv,hy'⟩

theorem band : Zero.Band u (22/15) (53/15) := by
  intro x hx
  norm_num [Zero.orderAt,u]
  grind

theorem Joint.large (h : Joint j q z w x (menu m) g)
    (hp : Nat.Prime q) (hq : 5≤q) (hc : InChart j z w x d) (hd : 0≤d) :
    -α*d ≤ g := by
  obtain ⟨y,hy,hv,hy'⟩ := hc
  have a := h.columns.neutral hp supported y hy hv _ hd hy'
  have h₅ : (5:ℝ)≤q := by exact_mod_cast hq
  have b := Zero.band_estimate (by linarith : (2:ℝ)≤q) hd
    (by norm_num) (by norm_num) (by linarith)
    (fun _ hz => Positive.outside supported (Or.inr (h₅.trans hz))) band a
  apply le_trans (le_of_eq ?_) b
  unfold α
  ring

end FC.Thirteen
#print axioms FC.Thirteen.Joint.near
#print axioms FC.Thirteen.Joint.large
