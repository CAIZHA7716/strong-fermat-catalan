import ATGMarkCorrections

/-! All symmetric requests are homogeneous in integral coordinates. Consequently the whole joint program has the base volume plus the square-order correction. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Matrix Finset

namespace Joint
variable {E : Type} [Field E] {e : ℕ} {v : Val E}
variable {A L : Type} [CommRing A] [CommRing L] {x a : ℝ}
variable {I : Type} [DecidableEq I]
theorem row_homog (n : ℕ) (p : Place A L v) (T : Two L) (j k : ℕ) (d : ℝ) (b r : ℕ) :
    ∀ t∈rows n p T j k d b r,Homog t := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  intro c w
  have he : p.σ ∘ (c • w)=p.σ c • (p.σ ∘ w) := by
    funext l
    simp
  simp only [request,output,he,mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem degree_homog (n : ℕ) (p : Place A L v) (T : Two L) (j k : ℕ) (d : ℝ) (m : ℕ) :
    ∀ t∈degree n p T j k d m,Homog t := by
  intro t ht
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ht
  exact row_homog _ _ _ _ _ _ _ _ _ hb

variable (s : System A L v I)
theorem first_homog (n : ℕ) (l : List I) :
    ∀ t∈s.initialProgram n l,Homog t := by
  induction l with
  | nil => simp [System.initialProgram]
  | cons i l ih =>
    intro t ht
    rw [System.initialProgram,List.mem_append] at ht
    exact ht.elim (ih t) (degree_homog _ _ _ _ _ _ _ t)

theorem all_homog (n : ℕ) (l u : List I) :
    ∀ t∈s.allProgram n l u,Homog t := by
  induction u with
  | nil => exact first_homog s n l
  | cons i u ih =>
    intro t ht
    rw [System.allProgram,List.mem_append] at ht
    exact ht.elim (ih t) (row_homog _ _ _ _ _ _ _ _ t)

variable [Fintype I]

omit [DecidableEq I] in
theorem replace_at {f g : I → ℝ} (i : I) (h : ∀ j,j≠i → f j=g j) :
    (∑ j,f j)+(g i-f i)=∑ j,g j := by
  rw [←eq_sub_iff_add_eq',←sum_sub_distrib,sum_eq_single i]
  · intro j _ he
    rw [h j he,sub_self]
  exact fun h => (h (mem_univ _)).elim

theorem initial_correction (n : ℕ) (l : List I) (x : ℝ) :
    Change.correction (s.initialProgram n l) x=∑ i,debt n (s.q.d i) x (orders l i) 0 := by
  induction l with
  | nil => simp [System.initialProgram,Change.correction,debt,orders]
  | cons i l ih =>
    rw [System.initialProgram,Change.append,degree_eq,ih,orders]
    have h := replace_at (f:=fun j => debt n (s.q.d j) x (orders l j) 0)
      (g:=fun j => debt n (s.q.d j) x (bump (orders l) i j) 0) i
      (fun j hj => by simp [bump,hj])
    simpa only [bump,ite_true] using h

theorem all_correction (n : ℕ) (l u : List I) (x : ℝ) :
    Change.correction (s.allProgram n l u) x=
    ∑ i,debt n (s.q.d i) x (orders l i) (orders u i) := by
  induction u with
  | nil => exact initial_correction s n l x
  | cons i u ih =>
    rw [System.allProgram,Change.append,scalar_eq,ih,orders]
    have h := replace_at (f:=fun j => debt n (s.q.d j) x (orders l j) (orders u j))
      (g:=fun j => debt n (s.q.d j) x (orders l j) (bump (orders u) i j)) i
      (fun j hj => by simp [bump,hj])
    simpa only [bump,ite_true] using h

theorem all_eq [IsDomain L] (b : Change A L v e x) (n : ℕ) (l u : List I) :
    b.total Set.univ (s.allProgram n l u)=
    e*volume (s.allProgram n l u) + ∑ i,debt n (s.q.d i) x (orders l i) (orders u i) := by
  obtain ⟨B,ω,V,_,_,h⟩ := s.allProgram_valid n l u
  rw [h.volume_eq,←all_correction]
  have he := b.total_eq h (fun _ _ _ => Set.mem_univ _) (all_homog s n l u)
  have hu : copies e (Set.univ : Set (Vec n A))=Set.univ := by ext;simp [copies]
  rw [hu] at he
  exact he

end Joint

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Joint.all_homog
#print axioms FC.Fibre.ATG.H.Power.Joint.all_correction
#print axioms FC.Fibre.ATG.H.Power.Joint.all_eq
