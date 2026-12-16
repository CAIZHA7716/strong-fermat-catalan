import ATGMarkSubstitute
import Mathlib.Algebra.BigOperators.Intervals

/-! Actual row-by-row evolution at one offset. A scalar layer requests every row, including the zeroth row. A degree layer requests only i>b. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet

variable {A L E : Type} [CommRing A] [CommRing L] [Field E] {v : Val E} {n : ℕ}
variable {p : Place A L v} {T : Two L} {j k : ℕ} {B : Two A} {ω : A}

def space (n : ℕ) (p : Place A L v) (B : Two A) (ω : A) (b r : ℕ) :=
  Set.range (column n B ω ∘ stage p b r)

theorem stage_step (b : ℕ) (i : Ix n) (u : Vec n A) :
    stage p b (i.val+1) (adjustCoord i p.e.ξ u)=stage p b i.val u := by
  funext j
  rw [stage,stage,cap_step b i j,adjustCoord]
  split <;> simp [pow_succ,mul_assoc,mul_left_comm]

variable (s : Step p T j k B ω)
include s in
theorem Step.advance [IsDomain L] (d : ℝ) {b : ℕ} {i : Ix n} (hb : b < i.val ∨ b=0) :
    Runs (space n p B ω b (i.val+1)) [request p T j k d b i] (space n p B ω b i.val)
      (d*s.amount n i.val) := by
  obtain ⟨hf,hc⟩ := (request p T j k d b i).advance
    (column n B ω ∘ stage p b (i.val+1)) i (s.pivot_val i) (s.read hb)
  have he : (column n B ω ∘ stage p b (i.val+1)) ∘ adjustCoord i p.e.ξ =
      column n B ω ∘ stage p b i.val := by
    funext u
    simp only [Function.comp_apply,stage_step]
  have hcut := hc.trans (congrArg Set.range he)
  rw [show d*s.amount n i.val=d*s.amount n i.val+0 from (add_zero _).symm]
  exact Runs.cons hf (by rw [space,hcut];exact Runs.nil _)

def idx (n m : ℕ) : Ix n := if h : m<n+1 then ⟨m,h⟩ else 0

def rows (n : ℕ) (p : Place A L v) (T : Two L) (j k : ℕ) (d : ℝ) (b r : ℕ) :=
  (List.range' r (n+1-r)).reverse.map (fun i => request p T j k d b (idx n i))

theorem rows_step (p : Place A L v) (T : Two L) (j k : ℕ) (d : ℝ) (b r : ℕ) (h : r<n+1) :
    rows n p T j k d b r =
      rows n p T j k d b (r+1) ++ [request p T j k d b (⟨r,h⟩ : Ix n)] := by
  rw [rows,rows,show n+1-r=n+1-(r+1)+1 by omega,List.range',List.reverse_cons,
    List.map_append]
  simp only [List.map_cons,List.map_nil,idx,dite_eq_left h]

theorem Step.rows_run [IsDomain L] (d : ℝ) {b r : ℕ} (hr : r≤n+1)
    (hb : b<r ∨ b=0) :
    Runs (space n p B ω b (n+1)) (rows n p T j k d b r) (space n p B ω b r)
      (d*∑ i∈Finset.Ico r (n+1),s.amount n i) := by
  induction hr using Nat.decreasingInduction with
  | self =>
    simp only [rows,Nat.sub_self,List.range'_zero,List.reverse_nil,List.map_nil,
      Finset.Ico_self,Finset.sum_empty,mul_zero]
    exact .nil _
  | of_succ r hr ih =>
    have hh := ih (by omega)
    rw [rows_step p T j k d b r hr,Finset.sum_eq_sum_Ico_succ_bot hr,
      mul_add,add_comm (d*s.amount n r)]
    exact hh.append (s.advance d (i:=⟨r,hr⟩) hb)

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Step.advance
#print axioms FC.Fibre.ATG.H.Power.Step.rows_run
