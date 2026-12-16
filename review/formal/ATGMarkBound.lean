import ATGMarkPrefix
import ATGMarkIntegral
import ATGLocalSource

/-! From rational single-column witnesses to both pointwise gain
bounds in H, §3.2. The common logarithmic unit is log q. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.ATG.H
open Local Jet FC.Positive Set FeeBridge
variable {P : Gain.Profile} {q k : ℕ} {t : Template q} {c u z w σ : ℝ}

def Ceiling (t : Template q) (c σ : ℝ) :=
  ∀ M∈patterns, ∀ k≤2, ∀ j<arity M k, ∀ x : ℚ, 0≤x →
    t.shift M k j x ≤ Local.count M k + c + σ*((q:ℝ)^k*x)/2

theorem count_slots (hs : Supported P) (hp : (2:ℝ)≤q) (hz : z∈Ico (1:ℝ) q) (hk : k≤2) :
    Local.count (pattern P q z) k =
      (Zero.orderAt P ((q:ℝ)^k*z/q):ℝ)+Zero.orderAt P ((q:ℝ)^k*z/(q:ℝ)^2) := by
  have hq : (0:ℝ)<q := by linarith
  have h₁ := outside hs (z:=z/q) (.inl ((div_lt_one hq).mpr hz.2))
  have h₂ := outside hs (z:=z/(q:ℝ)^2) (.inl ((div_lt_one (by positivity : (0:ℝ)<(q:ℝ)^2)).mpr
    (hz.2.trans_le (by nlinarith))))
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · simp [Local.count,h₁,h₂]
  · have he : (q:ℝ)*z/(q:ℝ)^2 = z/q := by field_simp
    simp [Local.count,arity,pattern,he,h₁,mul_div_cancel_left₀ _ hq.ne']
  have he : (q:ℝ)^2*z/q = (q:ℝ)*z := by field_simp
  simp only [Local.count,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    zero_add,arity,pattern,ite_true,one_ne_zero,ite_false,he,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hq.ne')]
  ring

theorem Ceiling.slot (h : Ceiling t c σ) (hs : Supported P) (hp : (2:ℝ)≤q)
    (hz : z∈Ico (1:ℝ) q) (hk : k≤2) (hw : 0≤w) :
    (t.column P).layers z k (w*z) ≤ bill P q c (σ*w) ((q:ℝ)^k*z) := by
  have hx := mul_nonneg hw (zero_le_one.trans hz.1)
  have hn := arity_eq P q z hk
  have hh (j : ℕ) (hj : j∈Finset.range (Zero.orderAt P ((q:ℝ)^k*z))) :
      (t.column P).read z k j (w*z) ≤
        Local.count (pattern P q z) k + c + σ*((q:ℝ)^k*(w*z))/2 := by
    refine FC.Positive.extend hx ((t.column P).cont z hz k hk j (Finset.mem_range.mp hj))
      (g:=fun x => Local.count (pattern P q z) k+c+σ*((q:ℝ)^k*x)/2) (by fun_prop) ?_
    intro x hx
    rw [t.rat]
    exact h _ (pattern_mem hs.sorted _ _) _ hk _ (hn.symm ▸ Finset.mem_range.mp hj) x hx
  apply (Finset.sum_le_sum hh).trans_eq
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,count_slots hs hp hz hk,bill]
  ring

theorem Ceiling.amount (h : Ceiling t c σ) (hs : Supported P) (hq : q.Prime)
    (hw : 0≤w) : (t.column P).amount w ≤ billSum P q c (σ*w) := by
  have hp : (2:ℝ)≤q := by exact_mod_cast hq.two_le
  have he := bandBill_eval hs hp c (σ*w)
  rw [Column.amount,←he.2]
  apply intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (t.integrable hs hq hw) he.1
  intro z hz
  have hz' : z∈Ico (1:ℝ) q := ⟨hz.1.le,hz.2⟩
  rw [Column.value_eq _ hs hp hz',bandBill]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h₀ := h.slot hs hp hz' (by decide : 0≤(2:ℕ)) hw
  have h₁ := h.slot hs hp hz' (by decide : 1≤(2:ℕ)) hw
  simp only [pow_zero,one_mul,pow_one] at h₀ h₁
  exact add_le_add (add_le_add h₀ (div_le_div_of_nonneg_right h₁ (by positivity)))
    (div_le_div_of_nonneg_right (h.slot hs hp hz' (by decide : 2≤(2:ℕ)) hw) (sq_nonneg _))

theorem Ceiling.gain_le (h : Ceiling t c σ) (hs : Supported P) (hq : q.Prime)
    (hw : 0≤w) :
    gain P t w ≤ oneCharge (rev P) q/2+c*lg q*R (rev P)+σ*w*Choice.massB P/2 := by
  have hlg : 0<lg q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hh := mul_le_mul_of_nonneg_right (h.amount hs hq (div_nonneg hw hlg.le)) hlg.le
  have hEq := gain_eq P t hq (w/lg q)
  rw [div_mul_cancel₀ _ hlg.ne'] at hEq
  rw [hEq,contacts_two hs hq]
  unfold billSum at hh
  have h' : σ*(w/lg q)*Choice.massB P/2*lg q=σ*w*Choice.massB P/2 := by field_simp
  linarith only [h',hh]

variable {K : Type} [Field K] [NumberField K] {X Y : K}
    {b : Local.PlaceRings K} {T : Atlas K}

theorem Data.local_unit (d : Data X Y) (ha : b.Actual T) (hs : Supported P) (v : Site K) :
    d.localGain T P v ≤ oneCharge (rev P) (rational v)/2+d.w v*Choice.massB P/2 := by
  have hy := d.unit v
  rw [←label_val] at hy
  have hq : (rational v).Prime := v.1.prop
  let a := b (rational v) hq (label v) (label_mem v)
  have h := (ha _ hq _ (label_mem v) _ hy).represents hy
  have hh : Ceiling (T (rational v) (label v) (d.y v)) 0 1 := by
    intro M hm k hk j hj x hx
    rw [add_zero,one_mul]
    exact h.unit_bound hq (a.normalized hq) a.bij hm hk hj x hx
  simpa only [Data.localGain,zero_mul,add_zero,one_mul] using hh.gain_le hs hq (d.nonneg v)

theorem Data.local_other (d : Data X Y) (ha : b.Actual T) (hs : Supported P) (v : Site K)
    (hc : Eqv (val v) (d.y v) c) :
    d.localGain T P v ≤ oneCharge (rev P) (rational v)/2+c*lg (rational v)*R (rev P)-
      d.w v*Choice.massB P/2 := by
  have hy := d.unit v
  rw [←label_val] at hy hc
  have hq : (rational v).Prime := v.1.prop
  let a := b (rational v) hq (label v) (label_mem v)
  have h := (ha _ hq _ (label_mem v) _ hy).represents hy
  have hy' : Eqv a.v ((a.model hq).chart (d.y v) hy).Y c := by
    change Eqv a.v (a.p.θ (a.coordinates.s _ hy)) c
    rw [Eqv,a.coordinates.image]
    exact (a.compatible _).trans hc
  have hh : Ceiling (T (rational v) (label v) (d.y v)) c (-1) := by
    intro M hm k hk j hj x hx
    rw [neg_one_mul,neg_div,←sub_eq_add_neg]
    exact h.other_bound hq (a.normalized hq) a.bij hm hk hj x hx hy'
  simpa only [Data.localGain,one_mul,neg_one_mul,neg_mul,neg_div,sub_eq_add_neg] using hh.gain_le hs hq (d.nonneg v)

end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.Data.local_unit
#print axioms FC.Fibre.ATG.H.Data.local_other
