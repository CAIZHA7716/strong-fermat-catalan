import ATGMarkLocalized
import ATGMarkReverse
import ATGMarkCharges
import ATGMarkSlotRun

/-! The first row is the unnormalised algebraic representative with balanced signed shifts. Any lifts to A[1/q] giving these first two layers and unit residual determinant suffice. Such lifts exist by clearing q. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Local Local.Period

variable {A C E : Type} [CommRing A] [CommRing C] [Field E] {v : Val E}
    {q : ℕ} {p : Period A q v}

structure Symbol (T : Thick p C) where
  c : C
  y : C
  unit : T.res c≠0

namespace Symbol
open Localized
variable {T : Thick p C} (S : Symbol T) (hv : Eqv v (q:E) 1) (u : ℚ)

def first (k : ℕ) := S.c*T.signed (u/2) k
def second (k : ℕ) := S.c*S.y*T.signed (-(u/2)) k

theorem first_unit (k : ℕ) : IsUnit (S.first u k) := by
  apply T.unit
  rw [first,map_mul]
  exact mul_ne_zero S.unit (T.signed_value _ _).ne

structure Display where
  M : ℕ → Two (Inverted A q)
  first : ∀ k,proj T hv (M k 0 0)=S.first u k
  second : ∀ k,proj T hv (M k 0 1)=S.second u k
  determinant : ∀ k,Eqv v (residue T hv (M k).det) 0

def lift (hf : Function.Bijective p.F) (x : C) :=
  Classical.choose (T.slot_surj hv hf 0 x)
theorem lift_proj (hf : Function.Bijective p.F) (x : C) :
    proj T hv (lift (T:=T) hv hf x)=x := Classical.choose_spec (T.slot_surj hv hf 0 x)

def display (hf : Function.Bijective p.F) : S.Display hv u where
  M := fun k => !![lift (T:=T) hv hf (S.first u k),lift (T:=T) hv hf (S.second u k);
                   0,lift (T:=T) hv hf (Ring.inverse (S.first u k))]
  first k := lift_proj hv hf _
  second k := lift_proj hv hf _
  determinant k := by
    rw [residue,RingHom.comp_apply,Matrix.det_fin_two]
    change Eqv v (T.res (proj T hv (lift (T:=T) hv hf (S.first u k) *
      lift (T:=T) hv hf (Ring.inverse (S.first u k)) - lift (T:=T) hv hf (S.second u k)*0))) 0
    rw [mul_zero,sub_zero,show _ = _ from (proj T hv).map_mul _ _,lift_proj,lift_proj,
      Ring.mul_inverse_cancel _ (S.first_unit u k),map_one]
    exact v.map_one

namespace Display
variable {S hv u} (D : S.Display hv u) [IsDomain A]
variable (hq : q.Prime) (hf : Function.Bijective p.F) (hr : Rooted p)
def family (N : ℕ) : System A (Inverted A q) v (Ix N) where
  q := orbitContact (prime hq) N
  p := fun i => place T hq hv hf i.val
  T := fun i => D.M i.val
  unit i := D.determinant i.val
  contact _ _ h := slot_contact hq hv hf hr (fun he => h (Fin.ext he))

theorem reduce (k : ℕ) (z : Vec 1 A) :
    proj T hv (output (place T hq hv hf k) (D.M k) (1 : Ix 1) z)=
      S.c*T.shifted S.y (u/2) (-(u/2)) (z 1) (z 0) k := by
  rw [output_one,map_add,map_mul,map_mul,Display.first D,Display.second D]
  change S.first u k * proj T hv (num (p:=p) k (z 1)) +
      S.second u k * proj T hv (num (p:=p) k (z 0)) = _
  rw [proj_num,proj_num,Symbol.first,Symbol.second,Thick.shifted,Thick.input,Thick.input]
  ring

end Display
end Symbol

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Symbol.display
#print axioms FC.Fibre.ATG.H.Power.Symbol.Display.reduce
