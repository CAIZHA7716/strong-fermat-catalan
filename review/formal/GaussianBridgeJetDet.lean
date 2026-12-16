import GaussianBridgeJetTouch

/-! The quadratic quotient of U³−ω³ is a unit with integral first
coefficient. This lets us recover the full valuation of the logarithmic
coefficient needed for each determinant, without a tame-extension theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Gauss.Jets
open Jet

variable {K E : Type} [Field K] [Field E] {v : Gauss.Val K}
  {x z q : ℕ} {a t u ω : K} {c : ℝ}

theorem delta_diff (hv : At v q) (h3 : q≠3) (j : Lift v E)
    (ha : a=1 ∨ a= -1) (hc : 1≤c) (h : Delta v u a c)
    (ho : ω^3=a) :
    Eqv v u 0 ∧ Diff j u 0 ∧ Eqv v ω 0 ∧ Diff j ω 0 := by
  obtain ⟨hva,da⟩ := sign_data ha j
  obtain ⟨hw,dw⟩ := cube_data (t:=ω) hv h3 j (by rw [ho];exact hva) (by rw [ho];exact da)
  have hs : Eqv v (u^3) 0 := by
    have hl : v a < v (u^3-a) := by
      rw [show v a=↑(0:ℝ) from hva,show v (u^3-a)=↑c from h.1,WithTop.coe_lt_coe]
      linarith
    simpa [Eqv] using (v.map_add_eq_of_lt_right hl).trans hva
  have ds : Diff j (u^3) 0 := by
    have dd : Diff j (u^3-a) 0 := ((h.2 j).diff h.1.ge).down (by linarith)
    simpa using dadd dd da (h.1.ge.down (by linarith)) hva.ge le_rfl
  obtain ⟨hu,du⟩ := cube_data hv h3 j hs ds
  exact ⟨hu,du,hw,dw⟩

theorem log_gap (hv : At v q) (h3 : q≠3) (j : Lift v E)
    (ha : a=1 ∨ a= -1) (hc : 1≤c) (h : Delta v u a c)
    (ho : ω^3=a) (hw : Eqv v (u-ω) c) : Log j (u-ω) (-1) := by
  obtain ⟨hu,du,hw',dw⟩ := delta_diff hv h3 j ha hc h ho
  have df : Diff j (u^2+u*ω+ω^2) 0 := by
    rw [sq,sq]
    have h1 : Ge v (u*u) 0 := by simpa using hu.ge.mul hu.ge
    have h2 : Ge v (u*ω) 0 := by simpa using hu.ge.mul hw'.ge
    have h3' : Ge v (ω*ω) 0 := by simpa using hw'.ge.mul hw'.ge
    exact dadd (dadd (dmul du du hu.ge hu.ge le_rfl) (dmul du dw hu.ge hw'.ge le_rfl)
      h1 h2 le_rfl) (dmul dw dw hw'.ge hw'.ge le_rfl) (h1.add h2) h3' le_rfl
  have e : u^3-a=(u^2+u*ω+ω^2)*(u-ω) := by rw [← ho];ring
  have hh := h.1
  have ll := h.2 j
  rw [e] at hh ll
  have hf : Eqv v (u^2+u*ω+ω^2) 0 := by simpa [Eqv] using val_cancel hh hw
  exact ll.cancel ((df.log hf).down (by norm_num)) hf.ne hw.ne (by norm_num)

theorem line_diff (hv : At v q) (h3 : q≠3) (j : Lift v E) (f : Frame K x z)
    (ht : Eqv v t 0) (dt : Diff j t 0) :
    Diff j (1-t) 0 ∧ Diff j (f.ζ-f.ζ^2*t) 0 := by
  have e : f.ζ^3=1 := by linear_combination (f.ζ-1)*f.hz
  obtain ⟨hz,dz⟩ := cube_data (t:=f.ζ) hv h3 j (by rw [e];exact one v) (by rw [e];exact d1 j)
  have dz' : Diff j (f.ζ^2) 0 := by rw [sq];exact dmul dz dz hz.ge hz.ge le_rfl
  have hz' : Ge v (f.ζ^2) 0 := by simpa using (hz.pow 2).ge
  exact ⟨(d1 j).sub dt (one v).ge ht.ge le_rfl,
    dz.sub (dmul dz' dt hz' ht.ge le_rfl) hz.ge (by simpa using hz'.mul ht.ge) le_rfl⟩

theorem det_log (hv : At v q) (h3 : q≠3) (j : Lift v E) (f : Frame K x z)
    (ha : a=1 ∨ a= -1) (hc : 1≤c) (h : Delta v f.U a c)
    (ho : ω^3=a) (hw : Eqv v (f.U-ω) c) : Log j (det f.ζ f.U ω) (-1) := by
  have hg : Eqv v (f.ζ-f.ζ^2) 0 := unit_gap hv h3 f.hz
  have dg : Diff j (f.ζ-f.ζ^2) 0 := by
    simpa using (line_diff hv h3 j f (one v) (d1 j)).2
  have lg : Log j (f.ζ-f.ζ^2) (-1) := (dg.log hg).down (by norm_num)
  have lh := log_gap hv h3 j ha hc h ho hw
  have e : det f.ζ f.U ω = -1*((f.ζ-f.ζ^2)*(f.U-ω)) := by unfold det;ring
  rw [e]
  exact ((log_neg1 j).down (by norm_num)).mul (lg.mul lh hg.ne hw.ne (by norm_num))
    (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero hg.ne hw.ne) (by norm_num)

end FC.Fibre.Gauss.Jets
#print axioms FC.Fibre.Gauss.Jets.det_log
