import Jet12Charge

/-! Check the depth and derivative of every affine row. This is
separate from the existing formal integrations of the same rows. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section
namespace FC.Fibre.Project12
open Jet Local12 Local12.Plan PQ

variable {q m : ℕ} {l : Bool} {p : Plan} {a b : Duo} {t : ℝ}

theorem Fits.exact_at (hp : 0≤depth q m l) (hw : 0≤wt a b t l)
    (hc : C a b t l=depth q m l) (hd : D a b t l=depth q m l-rootCost q m) :
    Fits q m l a b t := by
  have h := (rootCost_bounds q m).1
  unfold Fits;rw [hc,hd];exact ⟨hw,hp,by linarith,le_rfl,le_rfl⟩

theorem Fits.initial (h : start p≤m) (h₃ : q≠3) (h₂ : q=2 → m%2=0) (l : Bool) :
    Fits q m l (init p) (delta p) (scale p ((m:ℝ)-start p)) := by
  have ht : 0≤(m:ℝ)-start p := sub_nonneg.mpr (by exact_mod_cast h)
  have hk : rootCost q m=1 := ite_eq_right (fun ⟨he,hm⟩ => hm (h₂ he))
  apply exact_at
  · rw [depth,ite_eq_right h₃];positivity
  · unfold wt
    apply add_nonneg
    · cases p <;> cases l <;> norm_num [init,Jet.line]
    apply mul_nonneg
    · unfold scale;split <;> linarith
    cases p <;> cases l <;> norm_num [delta,Jet.line]
  · cases p <;> cases l <;>
      norm_num [C,scale,Jet.line,delta,init,start,depth,h₃] <;> ring
  rw [hk]
  cases p <;> cases l <;>
    norm_num [D,scale,Jet.line,delta,init,start,depth,h₃] <;> ring

theorem Fits.third (h : start p≤m) (l : Bool) :
    Fits 3 m l (ram p) (delta p) (scale p ((m:ℝ)-start p)) := by
  have ht : 0≤(m:ℝ)-start p := sub_nonneg.mpr (by exact_mod_cast h)
  have hs : 5≤(start p:ℝ) := by cases p <;> norm_num [start]
  apply exact_at
  · cases l <;> norm_num [depth] <;> linarith
  · unfold wt
    apply add_nonneg
    · cases p <;> cases l <;> norm_num [ram,Jet.line]
    apply mul_nonneg
    · unfold scale;split <;> linarith
    cases p <;> cases l <;> norm_num [delta,Jet.line]
  · cases p <;> cases l <;>
      norm_num [C,scale,Jet.line,delta,ram,start,depth] <;> ring
  cases p <;> cases l <;>
    norm_num [D,scale,Jet.line,delta,ram,start,depth,rootCost] <;> ring

theorem Fits.seven (p : Plan) (l : Bool) :
    Fits 2 7 l (odd₇ p) (delta p) (scale p 0) := by
  cases p <;> cases l <;>
    norm_num [Fits,C,D,wt,scale,Jet.line,delta,odd₇,depth,rootCost]

theorem Fits.nine (p : Plan) (l : Bool) (h : 9≤m) (ho : m%2≠0) :
    Fits 2 m l (odd₉ p) (delta p) (scale p ((m:ℝ)-9)) := by
  have ht : 0≤(m:ℝ)-9 := sub_nonneg.mpr (by exact_mod_cast h)
  apply exact_at
  · norm_num [depth];positivity
  · unfold wt
    apply add_nonneg
    · cases p <;> cases l <;> norm_num [odd₉,Jet.line]
    apply mul_nonneg
    · unfold scale;split <;> linarith
    cases p <;> cases l <;> norm_num [delta,Jet.line]
  · cases p <;> cases l <;>
      norm_num [C,scale,Jet.line,delta,odd₉,depth] <;> ring
  have hk : rootCost 2 m=2 := ite_eq_left ⟨rfl,ho⟩
  rw [hk]
  cases p <;> cases l <;>
    norm_num [D,scale,Jet.line,delta,odd₉,depth] <;> ring

end FC.Fibre.Project12
#print axioms FC.Fibre.Project12.Fits.initial
#print axioms FC.Fibre.Project12.Fits.third
#print axioms FC.Fibre.Project12.Fits.seven
#print axioms FC.Fibre.Project12.Fits.nine
