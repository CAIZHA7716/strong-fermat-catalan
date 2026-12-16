import ATGMarkSym

/-! Exact numerical contributions of the local triangular layer
map and change of coefficients. Level-wise dimensions, not the
preservation of square moments, are the invariant input. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.ATG.H.Sym
open Finset

theorem pivot (n : ℕ) (x z : ℝ) :
    (∑ i∈range (n+1),(i:ℝ)*(i*x+((n:ℝ)-i)*(z-x))) =
      J n*(x-z/2)+rank n*(n/2:ℝ)^2*z := by
  have h (i : ℕ) : (i:ℝ)*(i*x+((n:ℝ)-i)*(z-x)) =
      (i:ℝ)^2*(2*x-z)+(i:ℝ)*(n*(z-x)) := by ring
  simp_rw [h]
  rw [sum_add_distrib,←sum_mul,←sum_mul,(moment n).1,(moment n).2,J,rank]
  ring

theorem different (m : ℕ) :
    (∑ j∈range m, ((j:ℝ)+1/2))=(m:ℝ)^2/2 := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ];ring

theorem levels (m bound : ℕ) (hm : m≤bound) :
    (m:ℝ)^2=∑ j∈range bound,if j<m then 2*(j:ℝ)+1 else 0 := by
  have eq : (range bound).filter (· < m) = range m := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [←sum_filter,eq]
  have h := different m
  simp_rw [show ∀ j : ℕ,2*(j:ℝ)+1=2*(j+1/2) by intro j; ring]
  rw [←mul_sum,h]
  ring

def level {ι : Type} [Fintype ι] (f : ι → ℕ) (b : ℕ) :=
  #{i | b<f i}

theorem dimension_sum {ι : Type} [Fintype ι] (f : ι → ℕ) (bound : ℕ)
    (h : ∀ i, f i≤bound) :
    (∑ i,(f i:ℝ)^2) = ∑ b∈range bound, (level f b:ℝ)*(2*b+1) := by
  rw [sum_congr rfl (fun i _ => levels _ _ (h i)),sum_comm]
  apply sum_congr rfl
  intro b _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem squares {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    (f : ι → ℕ) (g : κ → ℕ) (h : φ → ℕ)
    (he : ∀ b,level f b=level g b+level h b) :
    (∑ i,(f i:ℝ)^2)=(∑ j,(g j:ℝ)^2)+(∑ l,(h l:ℝ)^2) := by
  let bound := (univ.sup f) + (univ.sup g) + (univ.sup h)
  have hf (i) : f i≤bound := by
    have := le_sup (f:=f) (mem_univ i)
    unfold bound
    omega
  have hg (j) : g j≤bound := by
    have := le_sup (f:=g) (mem_univ j)
    unfold bound
    omega
  have hh (l) : h l≤bound := by
    have := le_sup (f:=h) (mem_univ l)
    unfold bound
    omega
  rw [dimension_sum f bound hf,dimension_sum g bound hg,dimension_sum h bound hh,←sum_add_distrib]
  exact sum_congr rfl fun b _ => by rw [he,Nat.cast_add,add_mul]

end FC.Fibre.ATG.H.Sym
#print axioms FC.Fibre.ATG.H.Sym.pivot
#print axioms FC.Fibre.ATG.H.Sym.different
#print axioms FC.Fibre.ATG.H.Sym.squares
