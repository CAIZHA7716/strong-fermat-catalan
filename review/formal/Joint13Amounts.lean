import Joint13Dyadic
import Joint13Triadic
import Joint13Integral

/-! Extend each dyadic inequality from rational shifts, then integrate
the column. At three the shift is already rational. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Thirteen
open Jet Fibre.ATG.Local FC.Positive Set
variable {A E : Type} [CommRing A] [Field E] [IsDomain A] {v : Val E}
    {q : ℕ} {p : Period A q v} {r : Chart p} {z : ℝ} {M : Pattern}

theorem extend_above {x b : ℝ} {a : ℚ} (hx : (a:ℝ)≤x) (hb : x≤b)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hr : ∀ t : ℚ, (a:ℝ)≤t → (t:ℝ)≤b → f t≤g t) : f x≤g x := by
  have h := extend_below (x:=x-a) (c:=b-a) (sub_nonneg.mpr hx) (by linarith)
    (hf.comp (continuous_id.add (continuous_const (y:=(a:ℝ)))))
    (hg.comp (continuous_id.add (continuous_const (y:=(a:ℝ))))) (by
      intro t ht hb'
      have ht' : 0≤(t:ℝ) := by exact_mod_cast ht
      have hu := hr (t+a) (by rw [Rat.cast_add]; linarith) (by rw [Rat.cast_add]; linarith)
      rw [Rat.cast_add] at hu
      exact hu)
  simpa only [Function.comp_apply,Pi.add_apply,id_eq,sub_add_cancel] using h

section Dyadic
variable {p : Period A 2 v} {r : Chart p} {t : Template 2} {c : ℚ} {d : ℝ}
    (hq : Nat.Prime 2) (hv : Eqv v ((2:ℕ):E) 1) (ht : r.Represents t)
    (hy : Ge v r.Y c) (hd : Ge v r.D (-d))
    (hc : 0≤(c:ℝ)) (hc' : (c:ℝ)≤1) (hh : 1/2≤d) (hcd : 3/2≤(c:ℝ)+d)

omit [IsDomain A] in
include hq hv hy hc hc' hh hcd in
theorem dyadic_real (t : Template 2) (hz : z∈Ico (1:ℝ) 2) (hm : pattern u (2:ℕ) z=M)
    (f : ℝ → ℝ) (hf : Continuous f)
    (hr : ∀ x : ℚ, Zone r x c → Window c d x → f x≤score t M x) :
    f (c/4*z) ≤ (t.column u).value (c/4) z := by
  have hu : z∈Ico 1 ((2:ℕ):ℝ) := by simpa using hz
  rw [(t.column u).value_eq supported (by norm_num) hu]
  change f (c/4*z)≤(t.column u).work z (c/4*z)
  have h₁ : ((c/4:ℚ):ℝ)≤(c:ℝ)/4*z := by
    push_cast
    exact le_mul_of_one_le_right (by positivity) hz.1
  have h₂ : (c:ℝ)/4*z≤(c:ℝ)/2 := by
    linarith only [mul_le_mul_of_nonneg_left hz.2.le hc]
  apply extend_above h₁ h₂ hf ((t.column u).work_cont hu)
  intro x hl hr'
  push_cast at hl
  have h₀ : 0≤(x:ℝ) := by linarith
  have hZ : Zone r x c := ⟨hq,hv,by exact_mod_cast h₀,by norm_num; linarith,hc',hy⟩
  rw [work_eq t hm]
  exact hr x hZ ⟨h₀,hl,by linarith,hh,hcd,hc'⟩

include hq hv ht hy hd hc hc' hh hcd in
theorem amount_two : amountTwo c d ≤ (t.column u).amount (c/4) := by
  have hi := t.integrable supported hq (w:=(c:ℝ)/4) (by positivity)
  rw [bands_two,Column.amount]
  apply integral_four hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro z hz
    simp only [zero_mul,zero_add]
    exact dyadic_real hq hv hy hc hc' hh hcd t
      ⟨hz.1,hz.2.trans (by norm_num)⟩ (dyadic121 hz)
      (fun _ => (1-d)/2+(1+(c:ℝ))/4) continuous_const
      (fun _ h w => h.dyadic121 ht hd w)
  · intro z hz
    have he := dyadic_real hq hv hy hc hc' hh hcd t
      ⟨(by norm_num : (1:ℝ)≤5/4).trans hz.1,hz.2.trans (by norm_num)⟩ (dyadic120 hz)
      (fun x => (1-d+x)/2) (by fun_prop) (fun _ h w => h.dyadic120 ht hd w)
    linarith only [he]
  · intro z hz
    simp only [zero_mul,zero_add]
    exact dyadic_real hq hv hy hc hc' hh hcd t
      ⟨(by norm_num : (1:ℝ)≤22/15).trans hz.1,hz.2.trans (by norm_num)⟩ (dyadic220 hz)
      (fun _ => 1-3*d/2) continuous_const (fun _ h w => h.dyadic220 ht hd w)
  · intro z hz
    have he := dyadic_real hq hv hy hc hc' hh hcd t
      ⟨(by norm_num : (1:ℝ)≤53/30).trans hz.1,hz.2⟩ (dyadic210 hz)
      (fun x => 1/2-d+x/2) (by fun_prop) (fun _ h w => h.dyadic210 ht hd w)
    linarith only [he]

end Dyadic

section Triadic
variable {p : Period A 3 v} {r : Chart p} {t : Template 3} {d : ℝ}
    (hq : Nat.Prime 3) (hv : Eqv v ((3:ℕ):E) 1) (ht : r.Represents t)
    (hy : Ge v r.Y (1/2)) (hd : Ge v r.D (-d)) (hh : 1/2≤d)

theorem triadic_real (t : Template 3) (hz : z∈Ico (1:ℝ) 3) (hm : pattern u (3:ℕ) z=M) :
    (t.column u).value 0 z=score t M 0 := by
  have hu : z∈Ico 1 ((3:ℕ):ℝ) := by simpa using hz
  rw [(t.column u).value_eq supported (by norm_num) hu,zero_mul]
  simpa only [Rat.cast_zero,Column.work] using work_eq t hm 0

include hq hv ht hy hd hh in
theorem amount_three : amountThree d≤(t.column u).amount 0 := by
  have hi := t.integrable supported hq (w:=0) le_rfl
  have h : Zone r 0 (1/2) := ⟨hq,hv,le_rfl,by norm_num,by norm_num,hy⟩
  rw [bands_three,Column.amount]
  apply integral_four hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro z hz
    rw [zero_mul,zero_add,triadic_real t ⟨hz.1,hz.2.trans (by norm_num)⟩ (triadic120 hz)]
    exact h.triadic120 ht hd hh
  · intro z hz
    rw [zero_mul,zero_add,triadic_real t
      ⟨(by norm_num : (1:ℝ)≤53/45).trans hz.1,hz.2.trans (by norm_num)⟩ (triadic110 hz)]
    exact h.triadic110 ht
  · intro z hz
    rw [zero_mul,zero_add,triadic_real t
      ⟨(by norm_num : (1:ℝ)≤22/15).trans hz.1,hz.2.trans (by norm_num)⟩ (triadic210 hz)]
    exact h.triadic210 ht hd hh
  · intro z hz
    rw [zero_mul,zero_add,triadic_real t
      ⟨(by norm_num : (1:ℝ)≤5/3).trans hz.1,hz.2⟩ (triadic200 hz)]
    exact h.triadic200 ht hd hh

end Triadic
end FC.Thirteen
#print axioms FC.Thirteen.amount_two
#print axioms FC.Thirteen.amount_three
