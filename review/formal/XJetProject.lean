import XJetArch

/-! Obtain the two real roots from one embedding. At another embedding
the same unordered pair occurs, with six copies of each root. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.X.Orbit
open Real

variable {K : Type} [Field K] [CharZero K] {n A B C : ℕ} {z w : ℝ}
  (r : Orbit K A B C) (φ : K →+* ℂ)

def rep (a : Bool) := (r.point (a,false,0)).Z φ

theorem on_branch (h : Input n A B C) (k : Index) :
    Root (lin A B C) (if k.1 then r.p.rotated φ else r.p.mixed φ) ((r.point k).Z φ) := by
  rw [←r.p.mixed_branch φ k.1 k.2.1]
  exact (r.point k).root φ h

theorem repeated (h : Input n A B C) (k : Index) : (r.point k).Z φ=r.rep φ k.1 :=
  (r.on_branch φ h k).unique (r.on_branch φ h (k.1,false,0)) (lin_pos h)

theorem pair (h : Input n A B C) :
    Projection A B C (r.rep φ false) (r.rep φ true) ∨
    Projection A B C (r.rep φ true) (r.rep φ false) := by
  have h₁ : Root (lin A B C) (r.p.mixed φ) (r.rep φ false) := r.on_branch φ h (false,false,0)
  have h₂ : Root (lin A B C) (r.p.rotated φ) (r.rep φ true) := r.on_branch φ h (true,false,0)
  rcases r.p.values φ with ⟨e₁,e₂⟩|⟨e₁,e₂⟩
  · rw [e₁] at h₁
    rw [e₂] at h₂
    exact .inl ⟨h₁,h₂⟩
  · rw [e₁] at h₁
    rw [e₂] at h₂
    exact .inr ⟨h₂,h₁⟩

include r φ in
theorem project (h : Input n A B C) : ∃ z w, Projection A B C z w := by
  rcases r.pair φ h with hp|hp <;> exact ⟨_,_,hp⟩

theorem rep_log (h : Input n A B C) (hp : Projection A B C z w) :
    log (r.rep φ false)+log (r.rep φ true)=log z+log w := by
  rcases r.pair φ h with hh|hh
  · rw [hh.1.unique hp.1 (lin_pos h),hh.2.unique hp.2 (lin_pos h)]
  · rw [hh.1.unique hp.1 (lin_pos h),hh.2.unique hp.2 (lin_pos h),add_comm]

theorem infinity_sum (h : Input n A B C) (hp : Projection A B C z w) :
    (∑ k, (r.point k).infinity φ)=12*(arch A B C z w-lg C/12) := by
  simp_rw [Marked.log_eq _ φ h,r.repeated φ h]
  simp [Index,PairIdx,Fintype.sum_prod_type,arch]
  linarith only [r.rep_log φ h hp]

end FC.Fibre.X.Orbit
#print axioms FC.Fibre.X.Orbit.project
#print axioms FC.Fibre.X.Orbit.infinity_sum
