import ATGMarkPolyDiag
import ATGLocalTwo

/-! A place is read over a domain mapping to the residue field. Columns still come from the integral period ring. This separates localization from the restrictions on column coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet

variable {A L E : Type} [CommRing A] [CommRing L] [Field E] {v : Val E}

structure Place (A L : Type) [CommRing A] [CommRing L] {E : Type} [Field E] (v : Val E) where
  e : Local.Evaluation A v
  σ : A →+* L
  θ : L →+* E
  compat : ∀ a, θ (σ a)=e.θ a
  regular : σ e.ξ≠0
  ker : ∀ b, θ b=0 ↔ σ e.ξ∣b

namespace Place
variable (p : Place A L v)
abbrev π := p.σ p.e.ξ

theorem at_zero : p.θ p.π=0 := (p.ker _).mpr dvd_rfl

def Read (k : ℕ) (z : L) (y : E) := ∃ u, z=p.π^k*u ∧ p.θ u=y

variable {p : Place A L v} {k l : ℕ} {z w : L} {x y : E}

theorem Read.unique [IsDomain L] (h : p.Read k z x) (g : p.Read k z y) : x=y := by
  obtain ⟨u,h₀,rfl⟩ := h
  obtain ⟨u',h₁,rfl⟩ := g
  exact congrArg p.θ (mul_left_cancel₀ (pow_ne_zero _ p.regular) (h₀.symm.trans h₁))

theorem Read.next [IsDomain L] (h : p.Read k z x) : p.π^(k+1)∣z ↔ x=0 := by
  obtain ⟨u,rfl,rfl⟩ := h
  rw [p.ker,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ p.regular)]

theorem of_dvd (h : p.π^(k+1)∣z) : p.Read k z 0 := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨p.π*u,by rw [pow_succ,mul_assoc],by rw [map_mul,p.at_zero,zero_mul]⟩

theorem Read.add (h : p.Read k z x) (g : p.Read k w y) : p.Read k (z+w) (x+y) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨u',rfl,rfl⟩ := g
  exact ⟨u+u',(mul_add _ _ _).symm,map_add _ _ _⟩

theorem Read.mul (h : p.Read k z x) (g : p.Read l w y) : p.Read (k+l) (z*w) (x*y) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨u',rfl,rfl⟩ := g
  exact ⟨u*u',by rw [pow_add];ring,map_mul _ _ _⟩

theorem Read.right (h : p.Read k z x) (u : L) : p.Read k (z*u) (x*p.θ u) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨a*u,mul_assoc _ _ _,map_mul _ _ _⟩

theorem offset (p : Place A L v) (k : ℕ) (u : L) : p.Read k (p.π^k*u) (p.θ u) :=
  ⟨u,rfl,rfl⟩

theorem sum_read {ι : Type} (s : Finset ι) (z : ι → L) (x : ι → E)
    (h : ∀ i∈s, p.Read k (z i) (x i)) :
    p.Read k (∑ i∈s,z i) (∑ i∈s,x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Place

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Place.Read.next
#print axioms FC.Fibre.ATG.H.Power.Place.sum_read
