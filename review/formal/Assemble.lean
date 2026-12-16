import WideRun
import Uniform
import EdwardsRun

/-!
Conditional classification of the **values** (not the exponent tuples).
All unproved mathematical inputs are arguments. There is no closed proof of
Strong in this project. The two routes to PQExclusions are interchangeable.
-/
set_option autoImplicit false
namespace FC

def Solution (t : Triple) : Prop :=
  ∃ x y z i j k : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ i ∧ 2 ≤ j ∧ 2 ≤ k ∧
    1/(i:ℚ)+1/(j:ℚ)+1/(k:ℚ)<1 ∧ (x.gcd y).gcd z=1 ∧
    x^i+y^j=z^k ∧ canon (x^i) (y^j) (z^k)=t

def Strong : Prop := ten.Nodup ∧ ten.length=10 ∧ ∀ t, Solution t ↔ t∈ten

theorem solution_iff (t : Triple) : Solution t ↔ Realized t := by
  constructor
  · rintro ⟨x,y,z,i,j,k,hx,hy,hz,hi,hj,hk,hh,hg,he,ht⟩
    exact ⟨⟨x,y,z,i,j,k⟩,⟨hx,hy,hz,hi,hj,hk,
      (hyper_iff (i:=i) (j:=j) (k:=k) (by omega) (by omega) (by omega)).mpr hh,
      (primitive_equiv (by omega) (by omega) he).mpr hg,he⟩,ht⟩
  · rintro ⟨⟨x,y,z,i,j,k⟩,h,ht⟩
    change 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ i ∧ 2 ≤ j ∧ 2 ≤ k ∧ Hyper i j k ∧
      (x^i).gcd (y^j)=1 ∧ x^i+y^j=z^k at h
    obtain ⟨hx,hy,hz,hi,hj,hk,hh,hg,he⟩ := h
    exact ⟨x,y,z,i,j,k,hx,hy,hz,hi,hj,hk,
      (hyper_iff (i:=i) (j:=j) (k:=k) (by omega) (by omega) (by omega)).mp hh,
      (primitive_equiv (by omega) (by omega) he).mp hg,he,ht⟩

theorem strong_of_inputs (s : Inputs) : Strong :=
  ⟨ten_count.2,ten_count.1,fun t => (solution_iff t).trans (classification s t)⟩

structure Literature : Prop where
  beal : BealStatement
  fourFive : Covers 2 4 5
  fiveFive : Excludes 2 5 5
  old : ∀ n, Old23 n → Covers 2 3 n
  eleven : Covers 2 3 11
  thirteen : Covers 2 3 13
  edwards : Forms.EdwardsProjection

structure FourSix : Prop where
  four : ∀ n, 5 ≤ n → Covers 2 4 n
  fiveSix : Excludes 2 5 6

theorem uniform_branches (h : Covers 2 4 5) (geo : Uniform.Geometry) : FourSix where
  four := by
    intro n hn
    by_cases h5 : n=5
    · subst n
      exact h
    · exact (Uniform.four_all geo n (by omega)).covers
  fiveSix := Uniform.five_six geo

theorem assemble (lit : Literature) (pq : PQExclusions) (fs : FourSix)
    (g : UniformGeometry23) (f : FiniteTrace) : Inputs where
  beal := beal_covers lit.beal
  four := fs.four
  fiveFive := lit.fiveFive
  fiveSix := fs.fiveSix
  old := lit.old
  eleven := lit.eleven
  thirteen := lit.thirteen
  high := pq.high
  fiveHigh := pq.fiveHigh
  twentyFive := Forms.covers25 g lit.edwards (lit.old 7 (Or.inl rfl))
  largePrime := large_prime_of_bounds g f (lit.old 7 (Or.inl rfl))

theorem conditional_wide (lit : Literature) (pq : LooseGeometryPQ)
    (fs : Uniform.Geometry)
    (g : UniformGeometry23) (f : FiniteTrace) : Strong :=
  strong_of_inputs (assemble lit (from_loose pq) (uniform_branches lit.fourFive fs) g f)

theorem conditional_tight (lit : Literature) (pq : UniformGeometryPQ)
    (fs : Uniform.Geometry)
    (g : UniformGeometry23) (f : FiniteTrace) : Strong :=
  strong_of_inputs (assemble lit (from_tight pq) (uniform_branches lit.fourFive fs) g f)

end FC
#print axioms FC.solution_iff
#print axioms FC.strong_of_inputs
#check FC.conditional_wide
#print axioms FC.conditional_wide
#print axioms FC.conditional_tight
