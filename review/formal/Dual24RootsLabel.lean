import GaloisHull
import Dual24Map

/-! Each block starts with one cube root. The other sign of T gives
the inverse cube and the three phases yield all six distinct labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Thirteen.Dual.Roots
open Jet Fibre
variable {K : Type} [Field K] {z u b c : K}

def label (z u : K) (k : PairIdx 3) := z^k.2.val * (if k.1 then u⁻¹ else u)

theorem cube (hz : z^2+z+1=0) (u : K) (k : PairIdx 3) :
    (label z u k)^3=(if k.1 then u⁻¹ else u)^3 := by
  rw [label,mul_pow,← pow_mul,mul_comm k.2.val,pow_mul,(eisen hz).left,one_pow,one_mul]

theorem label_fiber (hz : z^2+z+1=0) (hu : fiber b c u) (hb : b≠0) (k : PairIdx 3) :
    fiber b c (label z u k) := by
  unfold fiber
  rw [cube hz]
  split
  · exact hu.inverse hb
  exact hu

variable [CharZero K]

theorem inverse_parameter (hu : fiber b c u) (hb : b≠0) (hc : c≠0) :
    parameter u⁻¹= -parameter u := by
  have hv := (hu.inverse hb).parameter_eq hc
  have hx := hu.parameter_eq hc
  have hn := pow_ne_zero 3 (hu.nonzero hb)
  rw [inv_pow] at hv
  have hh := congrArg (fun a : K => a*u^3) hv
  simp only [mul_assoc,sub_mul,add_mul,one_mul,inv_mul_cancel₀ hn] at hh
  apply mul_right_cancel₀ (hu.exclude hc).1
  linear_combination -hh + hx

theorem label_parameter (hz : z^2+z+1=0) (hu : fiber b c u) (hb : b≠0) (hc : c≠0)
    (k : PairIdx 3) : parameter (label z u k)=if k.1 then -parameter u else parameter u := by
  unfold parameter
  rw [cube hz]
  split
  · exact inverse_parameter hu hb hc
  rfl

theorem label_sq (hz : z^2+z+1=0) (hu : fiber b c u) (hb : b≠0) (hc : c≠0)
    (k : PairIdx 3) : (parameter (label z u k))^2=(parameter u)^2 := by
  rw [label_parameter hz hu hb hc]
  split <;> simp

theorem label_injective (hz : z^2+z+1=0) (hu : fiber b c u) (hb : b≠0) (hc : c≠0) :
    Function.Injective (label z u) := by
  rintro ⟨r,i⟩ ⟨s,k⟩ he
  have hh := congrArg parameter he
  rw [label_parameter hz hu hb hc,label_parameter hz hu hb hc] at hh
  have ht : parameter u≠ -parameter u := by
    intro h
    apply hu.parameter_ne hc
    linear_combination h/2
  have hrs : r=s := by cases r <;> cases s <;> simp [ht,Ne.symm ht] at hh ⊢
  subst s
  have hn : (if r then u⁻¹ else u)≠0 := by
    split
    · exact inv_ne_zero (hu.nonzero hb)
    exact hu.nonzero hb
  have hi := Project24.Roots.phase_injective hz
    (show z^i.val=z^k.val from mul_right_cancel₀ hn he)
  rw [hi]

structure Table (K : Type) [Field K] [CharZero K] (t : ℤ) (N : ℕ) where
  z : K
  hz : z^2+z+1=0
  base : Fin 4 → K
  root : ∀ i, fiber (t:K) (N:K) (base i)
  factors : Project24.Roots.Factors (((t:ℚ)/N:ℚ):K) (fun i => (parameter (base i))^2)

namespace Table
variable {t : ℤ} {N : ℕ} (s : Table K t N)

def W (i : Fin 4) := (parameter (s.base i))^2
def U (i : Fin 4) (k : PairIdx 3) := label s.z (s.base i) k
def point (i : Quad) := s.U i.1 i.2

theorem fiber_all (ht : t≠0) (i : Fin 4) (k : PairIdx 3) :
    fiber (t:K) (N:K) (s.U i k) :=
  label_fiber s.hz (s.root i) (by exact_mod_cast ht) k

theorem square (ht : t≠0) (hn : 0<N) (i : Fin 4) (k : PairIdx 3) :
    (parameter (s.U i k))^2=s.W i :=
  label_sq s.hz (s.root i) (by exact_mod_cast ht) (by exact_mod_cast hn.ne') k

theorem injective (ht : t≠0) (h₁ : t≠(N:ℤ)) (hn : 0<N) :
    Function.Injective s.point := by
  have hn' : (N:ℚ)≠0 := by exact_mod_cast hn.ne'
  have h₀ : (t:ℚ)/N≠0 := div_ne_zero (by exact_mod_cast ht) hn'
  have h₁' : (t:ℚ)/N≠1 := fun h => h₁ (by exact_mod_cast (div_eq_one_iff_eq hn').mp h)
  have hi : Function.Injective s.W := Project24.Roots.distinct
    (by exact_mod_cast h₀ : (((t:ℚ)/N:ℚ):K)≠0) (by exact_mod_cast h₁') s.factors
  rintro ⟨i,r⟩ ⟨k,l⟩ h
  change s.U i r=s.U k l at h
  have hik : i=k := hi (by rw [←s.square ht hn i r,←s.square ht hn k l,h])
  subst k
  have hr := label_injective s.hz (s.root i) (by exact_mod_cast ht) (by exact_mod_cast hn.ne') h
  rw [hr]

end Table
end FC.Thirteen.Dual.Roots
#print axioms FC.Thirteen.Dual.Roots.Table.injective
