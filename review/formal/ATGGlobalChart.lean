import ATGGlobalAlgebraic
import ATGGlobalFlags

/-! Even though the integer flag can vary at every place, it adds
no exceptional prime to the first-coefficient estimate. Its denominator
is a unit whenever the marked row is integral and its first entry a unit. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.ATG.H
open Jet Spectral Filter

variable {K : Type} [Field K] {v : Val K} {X Y y : K}

theorem Regular.mul (h : Regular v X) (k : Regular v Y) : Regular v (X*Y) :=
  ⟨(h.ge.mul k.ge).down (by simp),fun j => (h.diff j).mul (k.diff j) h.ge k.ge le_rfl⟩

theorem Regular.sub (h : Regular v X) (k : Regular v Y) : Regular v (X-Y) :=
  ⟨h.ge.sub k.ge,fun j => (h.diff j).sub (k.diff j) h.ge k.ge le_rfl⟩

theorem chart_regular (hX : Regular v X) (hY : Regular v Y)
    (hx : Eqv v X 0) (hy : Ge v y 0)
    (a b : ℤ × ℤ) (hd : a.1*b.2-a.2*b.1=1 ∨ a.1*b.2-a.2*b.1= -1)
    (ht : ∃ c : K, c≠0 ∧ X=c*(a.1+y*b.1) ∧ Y=c*(a.2+y*b.2)) :
    Regular v y := by
  obtain ⟨c,_,h₁,h₂⟩ := ht
  let D := X*b.2-Y*b.1
  let N := Y*a.1-X*a.2
  have hD : Regular v D := (hX.mul (reg_int v _)).sub (hY.mul (reg_int v _))
  have hN : Regular v N := (hY.mul (reg_int v _)).sub (hX.mul (reg_int v _))
  have he : D=c*↑(a.1*b.2-a.2*b.1) := by
    unfold D
    rw [h₁,h₂,Int.cast_sub,Int.cast_mul,Int.cast_mul]
    ring
  have he' : v D=v c := by
    rcases hd with h|h
    · rw [he,h,Int.cast_one,mul_one]
    · rw [he,h,Int.cast_neg,Int.cast_one,mul_neg_one,v.map_neg]
  have hk : Ge v ((a.1:K)+y*b.1) 0 :=
    (reg_int v _).ge.add ((hy.mul (reg_int v _).ge).down (by simp))
  have hu : Eqv v D 0 := by
    apply le_antisymm _ hD.ge
    rw [he',←show v X=↑(0:ℝ) from hx,h₁,v.map_mul]
    exact le_add_of_nonneg_right (by simpa only [Ge,WithTop.coe_zero] using hk)
  have hh : y=N/D := by
    apply (eq_div_iff hu.ne).mpr
    unfold N D
    rw [h₁,h₂]
    ring
  rw [hh]
  exact hN.unitDiv hD hu

variable [NumberField K]

theorem nonzero (h : nonrational X Y) : X≠0 := by
  intro e
  subst X
  exact h (Arch.emb K 0) ⟨0,1,Or.inr one_ne_zero,by simp⟩

theorem Data.eventually_chart (d : Data X Y) (hn : nonrational X Y) :
    ∀ᶠ v : Site K in cofinite, Regular (val v) (d.y v) := by
  filter_upwards [eventually_regular X,eventually_regular Y,eventually_unit (nonzero hn)]
    with v hX hY hx
  exact chart_regular hX hY hx (d.unit v) (d.a v) (d.b v) (d.det v) (d.chart v)

end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.chart_regular
#print axioms FC.Fibre.ATG.H.Data.eventually_chart
