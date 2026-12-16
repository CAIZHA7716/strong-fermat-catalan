import TestMark

/-! Reassemble the separated one- and two-layer gains into a single
integral on the original frequency axis. Closed-open intervals give an
exact identity at every point, even at layer changes. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FC.Positive
open Gain Real Set MeasureTheory intervalIntegral

def Good (I : Segment) :=
  1≤(I.1:ℝ) ∧ (I.1:ℝ)<I.2.1 ∧ (I.2.1:ℝ)≤5
def Sorted (P : Profile) := P.Pairwise (fun I J => (I.2.1:ℝ)≤J.1)
structure Supported (P : Profile) : Prop where
  good : ∀ I∈P, Good I
  sorted : Sorted P
  mass_pos : 0<(mass P:ℝ)

def branch (n : ℕ) (c d x : ℝ) :=
  if n=2 then min x (min d (2*c-x)) else if n=1 then min (x/2) (c-x/2) else 0

def iso (P : Profile) (c d w z : ℝ) := branch (Zero.orderAt P z) c d (w*z)
def density (P : Profile) (c d w z : ℝ) := iso P c d w z/z^2

def pieceFn (I : Segment) (c d w : ℝ) (z : ℝ) :=
  (Ico (I.1:ℝ) (I.2.1:ℝ)).indicator
    (fun y => (if I.2.2 then I₂ c d w y else I₁ c w y)/y^2) z

variable {P : Profile} {I : Segment} {z : ℝ}

theorem absent (h : ∀ J∈P, ¬((J.1:ℝ)≤z ∧ z<J.2.1)) :
    Zero.orderAt P z=0 := by
  unfold Zero.orderAt
  rw [List.map_congr_left (g:=fun _ => (0:ℕ)) (fun J hj => by simp only [h J hj,ite_false])]
  exact List.sum_map_zero

theorem outside (hp : Supported P) (h : z<1 ∨ 5≤z) : Zero.orderAt P z=0 := by
  apply absent
  intro J hj hz
  have hJ := hp.good J hj
  rcases h with h|h
  · exact h.not_ge (hJ.1.trans hz.1)
  · exact hz.2.not_ge (hJ.2.2.trans h)

theorem decompose (hs : Sorted (I::P)) (c d w : ℝ) :
    density (I::P) c d w = fun z => pieceFn I c d w z + density P c d w z := by
  funext z
  have he : Zero.orderAt (I::P) z =
      (if (I.1:ℝ)≤z ∧ z<I.2.1 then (if I.2.2 then 2 else 1) else 0)+Zero.orderAt P z := by
    simp only [Zero.orderAt,List.map_cons,List.sum_cons]
  by_cases hz : (I.1:ℝ)≤z ∧ z<I.2.1
  · have ht : Zero.orderAt P z=0 := by
      apply absent
      intro J hj hh
      exact hz.2.not_ge (((List.pairwise_cons.mp hs).1 J hj).trans hh.1)
    cases hk : I.2.2 <;>
      simp [density,iso,branch,he,hz,ht,hk,pieceFn,indicator,I₂,I₁]
  · simp [density,iso,he,hz,pieceFn,indicator]

theorem pieceFn_eval (h : Good I) (c d w : ℝ) :
    Integrable (pieceFn I c d w) volume ∧ (∫ z, pieceFn I c d w z)=piece c d w I := by
  have ha := zero_lt_one.trans_le h.1
  have hab := h.2.1.le
  let f (y : ℝ) := if I.2.2 then I₂ c d w y else I₁ c w y
  have hf : Continuous f := by
    unfold f
    split
    · exact cont2 _ _ _
    · exact cont1 _ _
  have hi : IntegrableOn (fun y => f y/y^2) (Ico (I.1:ℝ) I.2.1) volume := by
    rw [integrableOn_Ico_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp (weighted_int ha hab hf)
  refine ⟨hi.integrable_indicator measurableSet_Ico,?_⟩
  unfold pieceFn
  rw [MeasureTheory.integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo,← integral_of_le hab]
  cases hk : I.2.2 <;> simp only [piece,hk,Bool.false_eq_true,ite_false,ite_true]

theorem area_all (hg : ∀ I∈P, Good I) (hs : Sorted P) (c d w : ℝ) :
    Integrable (density P c d w) volume ∧ (∫ z, density P c d w z)=area P c d w := by
  induction P with
  | nil =>
    have he : density [] c d w=fun _ => 0 := by
      funext z
      simp [density,iso,branch,Zero.orderAt]
    simp [he,area]
  | cons I P ih =>
    have h₀ := pieceFn_eval (hg I List.mem_cons_self) c d w
    have h₁ := ih (fun J hj => hg J (List.mem_cons_of_mem _ hj)) (List.pairwise_cons.mp hs).2
    rw [decompose hs]
    refine ⟨h₀.1.add h₁.1,?_⟩
    rw [integral_add h₀.1 h₁.1,h₀.2,h₁.2]
    simp only [area,List.map_cons,List.sum_cons]

theorem area_positive (h : Supported P) (c d w : ℝ) :
    (∫ z in Ioi (0:ℝ), density P c d w z)=area P c d w := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, (area_all h.good h.sorted c d w).2]
  intro z hz
  have h1 : z<1 := (le_of_not_gt hz).trans_lt zero_lt_one
  simp [density,iso,outside h (Or.inl h1),branch]

end FC.Positive
#print axioms FC.Positive.area_positive
