import ATGMarkRows
import ATGMarkMoment

/-! One completed rank-two layer imposes i new conditions on monomial i and recovers exactly the column basis induced by multiplying the first rank-two column by the parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Matrix Finset

variable {A L E : Type} [CommRing A] [CommRing L] [Field E] {v : Val E}
variable {p : Place A L v} {T : Two L} {j k n : ℕ} {B : Two A} {ω : A}
variable (s : Step p T j k B ω)

def columns (n : ℕ) (B : Two A) (ω : A) := Set.range (column n B ω)
def degree (n : ℕ) (p : Place A L v) (T : Two L) (j k : ℕ) (d : ℝ) (m : ℕ) :=
  (List.range m).flatMap (fun b => rows n p T j k d b (b+1))

theorem first_space (n : ℕ) : space n p B ω 0 (n+1)=columns n B ω := by
  have hh : stage p 0 (n+1) = (id : Vec n A → _) := by
    funext u i
    simp [stage,cap_top]
  rw [space,hh,Function.comp_id,columns]

theorem higher_space (n b : ℕ) : space n p B ω b (b+1)=space n p B ω (b+1) (n+1) := by
  have hh : stage p b (b+1) = (stage p (b+1) (n+1) : Vec n A → _) := by
    funext u i
    simp only [stage,cap_top,cap_bottom]
  rw [space,space,hh]

theorem final_space (n : ℕ) : space n p B ω n (n+1)=columns n (B*dil p.e.ξ) ω := by
  unfold space columns
  congr 1
  funext u
  rw [Function.comp_apply,column,column,ρ_mul,ρ_dil,←mulVec_mulVec]
  congr 2
  funext i
  rw [stage,cap_top,min_eq_right (Nat.le_of_lt_succ i.isLt),mulVec_diagonal]

theorem all_space (n : ℕ) : space n p B ω 0 0=columns n B (ω*p.e.ξ) := by
  have hh : (stage p 0 0 : Vec n A → _)=fun u => p.e.ξ • u := by
    funext u i
    simp only [stage,cap_zero,pow_one,Pi.smul_apply,smul_eq_mul]
  unfold space columns
  congr 1
  funext u
  rw [Function.comp_apply,hh,column,column,mulVec_smul,mul_smul]

theorem Step.offsets [IsDomain L] {m n : ℕ} (hm : m≤n) (d : ℝ) :
    Runs (columns n B ω) (degree n p T j k d m) (space n p B ω m (n+1))
      (d*∑ b∈range m,∑ i∈Ico (b+1) (n+1),s.amount n i) := by
  induction m with
  | zero =>
    rw [degree,List.range_zero,List.flatMap_nil,first_space,range_zero,sum_empty,mul_zero]
    exact Runs.nil _
  | succ m ih =>
    have hh := s.rows_run d (r:=m+1) (b:=m) (n:=n) (by omega) (.inl (by omega))
    rw [higher_space] at hh
    rw [degree,List.range_succ,List.flatMap_append,List.flatMap_singleton,sum_range_succ,mul_add]
    exact (ih (by omega)).append hh

theorem offset_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ b∈range n,∑ i∈Ico (b+1) (n+1),f i) =
      ∑ i∈range (n+1),(i:ℝ)*f i := by
  have he (b : ℕ) : Ico (b+1) (n+1) = (range (n+1)).filter (fun i => b < i) := by
    ext i
    simp only [mem_Ico,mem_filter,mem_range];omega
  simp_rw [he,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hh : (range n).filter (fun b => b < i) = range i := by
    ext b
    simp only [mem_filter,mem_range] at hi ⊢
    omega
  rw [←sum_filter,hh,sum_const,card_range,nsmul_eq_mul]

theorem Step.offset_value (n : ℕ) :
    (∑ i∈range (n+1),(i:ℝ)*s.amount n i) =
      Sym.J n*(s.x-(s.x+s.y)/2)+Sym.rank n*(n/2:ℝ)^2*(s.x+s.y)+
        Sym.rank n*(n/2:ℝ)*s.c := by
  have hh := Sym.pivot n s.x (s.x+s.y)
  rw [add_sub_cancel_left] at hh
  have he (i : ℕ) : (i:ℝ)*s.amount n i =
      (i:ℝ)*(i*s.x+((n:ℝ)-i)*s.y)+(i:ℝ)*s.c := by unfold Step.amount;ring
  simp_rw [he]
  rw [sum_add_distrib,hh,←sum_mul,(Sym.moment n).1,Sym.rank]
  ring

theorem Step.scalar_value (n : ℕ) :
    (∑ i∈range (n+1),s.amount n i) = Sym.rank n*(s.c+(n/2:ℝ)*(s.x+s.y)) := by
  simp only [Step.amount,sub_mul,sum_add_distrib,sum_sub_distrib,←sum_mul,(Sym.moment n).1,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,Sym.rank]
  ring

theorem Step.degree_run [IsDomain L] (n : ℕ) (d : ℝ) :
    Runs (columns n B ω) (degree n p T j k d n) (columns n (B*dil p.e.ξ) ω)
      (d*(Sym.J n*(s.x-(s.x+s.y)/2)+Sym.rank n*(n/2:ℝ)^2*(s.x+s.y)+
        Sym.rank n*(n/2:ℝ)*s.c)) := by
  have he := s.offsets (m:=n) (le_refl n) d
  rwa [final_space,offset_sum,s.offset_value] at he

theorem Step.scalar_run [IsDomain L] (n : ℕ) (d : ℝ) :
    Runs (columns n B ω) (rows n p T j k d 0 0) (columns n B (ω*p.e.ξ))
      (d*(Sym.rank n*(s.c+(n/2:ℝ)*(s.x+s.y)))) := by
  have he := s.rows_run d (r:=0) (b:=0) (n:=n) (by omega) (.inr rfl)
  rwa [first_space,all_space,←range_eq_Ico,s.scalar_value] at he

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Step.degree_run
#print axioms FC.Fibre.ATG.H.Power.Step.scalar_run
