import Basis

/- Contiguous excerpt for the conditional proof. See excerpts.json. -/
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

end FC
