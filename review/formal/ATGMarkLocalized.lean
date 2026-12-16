import ATGMarkPower
import ATGLocalSlotIso
import ATGLocalValueSet

/-! Work over the actual localization A[1/q], with the kth Frobenius power on the numerator. Reading the first two layers there is exactly reading in the square-zero quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Local Local.Period

variable {A C E : Type} [CommRing A] [CommRing C] [Field E] {v : Val E}
    {q : ℕ} {p : Period A q v}

namespace Localized
variable (T : Thick p C) (hq : q.Prime) (hv : Eqv v (q:E) 1) (hf : Function.Bijective p.F)

def proj := T.slotMap hv 0
def residue := T.res.comp (proj T hv)
def num (k : ℕ) := (algebraMap A (Inverted A q)).comp (p.fr k)

theorem proj_base (a : A) : proj T hv (algebraMap A (Inverted A q) a) = T.ι a :=
  T.numerator hv 0 a

theorem residue_base (a : A) : residue T hv (algebraMap A (Inverted A q) a) = p.θ a := by
  rw [residue,RingHom.comp_apply,proj_base,T.agree]

theorem proj_num (k : ℕ) (a : A) : proj T hv (num (p:=p) k a)=T.emb k a := by
  rw [num,RingHom.comp_apply,proj_base];rfl

theorem num_param (k : ℕ) :
    num (p:=p) k (p.eval hf k).ξ=algebraMap A (Inverted A q) p.ξ := by
  rw [num,RingHom.comp_apply]
  exact congrArg (algebraMap A (Inverted A q)) (p.image_divisor hf k)

variable [IsDomain A]

def place (k : ℕ) : Place A (Inverted A q) v where
  e := p.eval hf k
  σ := num (p:=p) k
  θ := residue T hv
  compat a := residue_base T hv (p.fr k a)
  regular := by
    rw [num_param hf]
    have hi := IsLocalization.injective (Inverted A q)
      (powers_le_nonZeroDivisors_of_noZeroDivisors (p.prime_ne hv))
    exact fun h => p.xi_ne hq hv (hi (h.trans (map_zero _).symm))
  ker b := by
    rw [num_param hf]
    exact p.away_ker (residue T hv) (residue_base T hv) b

theorem proj_param (k : ℕ) :
    proj T hv (place T hq hv hf k).π=T.ι p.ξ := by
  change proj T hv (num (p:=p) k (p.eval hf k).ξ)=_
  rw [num_param,proj_base]

theorem read_iff (k : ℕ) {j : ℕ} (hj : j<2) (z : Inverted A q) (x : E) :
    (place T hq hv hf k).Read j z x ↔ T.read (proj T hv z) j x := by
  let R := place T hq hv hf k
  have he (z : Inverted A q) : T.res (proj T hv z)=R.θ z := rfl
  have hh : proj T hv R.π=T.ι p.ξ := proj_param T hq hv hf k
  constructor
  · rintro ⟨u,rfl,hu⟩
    exact ⟨proj T hv u,by rw [map_mul,map_pow,proj_param],hu⟩
  rintro ⟨u,hu,rfl⟩
  interval_cases j
  · rw [pow_zero,one_mul] at hu
    exact ⟨z,by simp,by rw [←hu];rfl⟩
  rw [pow_one] at hu
  have hz : R.θ z=0 := by
    rw [←he,hu,map_mul,T.agree,p.zero,zero_mul]
  obtain ⟨a,ha⟩ := (R.ker _).mp hz
  rw [ha,map_mul,hh] at hu
  have h₀ := (T.ann (proj T hv a-u)).mp (by rw [mul_sub,hu,sub_self])
  rw [map_sub,sub_eq_zero,he] at h₀
  exact ⟨a,by rw [pow_one];exact ha,h₀⟩

theorem cut_iff (k : ℕ) {j : ℕ} (hj : 0<j) (hj' : j≤2) (z : Inverted A q) :
    (place T hq hv hf k).π^j∣z ↔ T.cut (proj T hv z) j := by
  let R := place T hq hv hf k
  have he (z : Inverted A q) : T.res (proj T hv z)=R.θ z := rfl
  have hh : proj T hv R.π=T.ι p.ξ := proj_param T hq hv hf k
  change R.π^j∣z ↔ _
  rw [Thick.cut,he,R.ker]
  interval_cases j
  · simp
  simp only [forall_const]
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨(dvd_pow_self _ (by decide : 2≠0)).trans (dvd_mul_right _ _),?_⟩
    rw [map_mul,map_pow,hh,sq,(T.ann _).mpr (by rw [T.agree,p.zero]),zero_mul]
  rintro ⟨⟨u,rfl⟩,hu⟩
  rw [map_mul,hh,T.ann,he,R.ker] at hu
  rw [sq]
  exact mul_dvd_mul dvd_rfl hu

end Localized

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Localized.read_iff
#print axioms FC.Fibre.ATG.H.Power.Localized.cut_iff
