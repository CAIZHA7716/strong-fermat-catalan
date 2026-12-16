import ATGMarkAxis
import ATGMarkGlobal

/-! The axis test is supported at a single rational prime, with
total weight R. It has zero cost and zero projective height.
Its actual gain is (C⁰ − B R)/2. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.ATG.H
open Jet Spectral Local FeeBridge FC.Positive Set
variable {K : Type} [Field K] [NumberField K] {P : Gain.Profile}
  {q l k : ℕ} {w z : ℝ} {t : Template q} {a : PlaceRing K q l}

theorem axis_slot (hs : Supported P) {hq : q.Prime} (h : a.actual hq 1 t)
    (hz : z∈Ico (1:ℝ) q) (hk : k≤2) (hw : 0≤w) :
    (t.column P).layers z k (w*z) = bill P q 0 (-w) ((q:ℝ)^k*z) := by
  have hp : (2:ℝ)≤q := by exact_mod_cast hq.two_le
  have hx := mul_nonneg hw (zero_le_one.trans hz.1)
  have hn := arity_eq P q z hk
  let f (x : ℝ) := Local.count (pattern P q z) k - (q:ℝ)^k*x/2
  have hf : Continuous f := by unfold f; fun_prop
  have hh (j : ℕ) (hj : j∈Finset.range (Zero.orderAt P ((q:ℝ)^k*z))) :
      (t.column P).read z k j (w*z) = f (w*z) := by
    have hc := (t.column P).cont z hz k hk j (Finset.mem_range.mp hj)
    have he (x : ℚ) (hx : 0≤x) : (t.column P).read z k j x=f x := by
      rw [t.rat]
      exact axis_shift hq (a.normalized hq) a.bij h.axis (pattern_mem hs.sorted _ _) hk
        (hn.symm ▸ Finset.mem_range.mp hj) x hx
    exact le_antisymm (FC.Positive.extend hx hc hf fun x h => (he x h).le)
      (FC.Positive.extend hx hf hc fun x h => (he x h).ge)
  rw [Column.layers,Finset.sum_congr rfl hh,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold f
  rw [count_slots hs hp hz hk,bill]
  ring

theorem axis_amount (hs : Supported P) {hq : q.Prime} (h : a.actual hq 1 t)
    (hw : 0≤w) : (t.column P).amount w = billSum P q 0 (-w) := by
  have hp : (2:ℝ)≤q := by exact_mod_cast hq.two_le
  rw [Column.amount,←(bandBill_eval hs hp 0 (-w)).2]
  apply interior (by linarith)
  intro z hz hz'
  have hu : z∈Ico (1:ℝ) q := ⟨hz.le,hz'⟩
  rw [Column.value_eq _ hs hp hu,axis_slot hs h hu (by decide : 0≤(2:ℕ)) hw,
    axis_slot hs h hu (by decide : 1≤(2:ℕ)) hw,axis_slot hs h hu (by decide : 2≤(2:ℕ)) hw,
    pow_zero,one_mul,pow_one,bandBill]

theorem axis_gain (hs : Supported P) {hq : q.Prime} (h : a.actual hq 1 t)
    (hw : 0≤w) :
    gain P t w = oneCharge (rev P) q/2 - w*Choice.massB P/2 := by
  have hlg : 0<lg q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hEq := gain_eq P t hq (w/lg q)
  rw [div_mul_cancel₀ _ hlg.ne'] at hEq
  rw [hEq,axis_amount hs h (div_nonneg hw hlg.le),contacts_two hs hq,billSum]
  have h' : -(w/lg q)*Choice.massB P/2*lg q= -(w*Choice.massB P/2) := by field_simp
  linarith only [h']

def axis (K : Type) [Field K] [NumberField K] {P : Gain.Profile}
    (hs : Supported P) : Data (0:K) 1 where
  a _ := (1,0)
  b _ := (-1,1)
  y _ := 1
  w v := if rational v=2 then R (rev P) else 0
  det _ := Or.inl (by norm_num)
  chart _ := ⟨1,one_ne_zero,by simp,by simp⟩
  unit v := (val_one _).ge
  nonneg _ := ite_nonneg (total_pos hs).le le_rfl
  support := finite _ {2} (fun v hv => ite_eq_right (by simpa only [Finset.mem_singleton] using hv))

theorem axis_weight (K : Type) [Field K] [NumberField K] (hs : Supported P) :
    HasSum (fun v => mass v*(axis K hs).w v) (R (rev P)) := by
  let f := fun v => mass v*(axis K hs).w v
  have h : Summable f := summable_of_hasFiniteSupport ((axis K hs).support.mul_right mass)
  have eq : collect f = fun q => if q=2 then R (rev P) else 0 := by
    funext q
    by_cases hq : q=2
    · subst q
      rw [collect,dite_eq_left Nat.prime_two,ite_eq_left rfl]
      change (∑ z : Finite.Over K ⟨2,Nat.prime_two⟩, Finite.mass K ⟨2,Nat.prime_two⟩ z *
        (if (2:ℕ)=2 then R (rev P) else 0))=_
      rw [←Finset.sum_mul,ite_eq_left rfl]
      exact (congrArg (fun t : ℝ => t * R (rev P))
        (Finite.sum_mass K ⟨2,Nat.prime_two⟩)).trans (one_mul _)
    rw [collect,ite_eq_right hq]
    split
    · exact Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (ite_eq_right hq)
    rfl
  have hh := (collect_sum h).tsum_eq
  rw [eq,tsum_eq_single 2] at hh
  · rw [ite_eq_left rfl] at hh
    exact hh.symm ▸ h.hasSum
  exact fun q hq => ite_eq_right hq

theorem axis_total {rings : Local.PlaceRings K} {T : Atlas K} (ha : rings.Actual T)
    (hs : Supported P) :
    HasSum (fun v => mass v*(axis K hs).localGain T P v)
      ((charges (rev P)-Choice.massB P*R (rev P))/2) := by
  have hh := ((contact_sum K hs).div_const 2).sub
    ((axis_weight K hs).mul_right (Choice.massB P/2))
  have he : charges (rev P)/2 - R (rev P)*(Choice.massB P/2) =
      (charges (rev P)-Choice.massB P*R (rev P))/2 := by ring
  rw [he] at hh
  refine hh.congr_fun ?_
  intro v
  have h := ha (rational v) v.1.prop (label v) (label_mem v) 1 (val_one _).ge
  simp only [Data.localGain,contact]
  change mass v * gain P (T (rational v) (label v) 1) ((axis K hs).w v) = _
  rw [axis_gain hs h ((axis K hs).nonneg v)]
  ring

end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.axis_gain
#print axioms FC.Fibre.ATG.H.axis_weight
#print axioms FC.Fibre.ATG.H.axis_total
