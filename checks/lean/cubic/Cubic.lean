import Mathlib.Tactic.Ring

/-! Polarized binary cubics. All substitutions work over any commutative ring. -/
namespace SFC3

structure BasisMap (R : Type*) where
  p : R
  q : R
  u : R
  v : R

structure Cubic (R : Type*) where
  A : R
  B : R
  C : R
  D : R

variable {R : Type*} [CommRing R]

namespace BasisMap
variable (M N : BasisMap R)

def fst (x y : R) := M.p*x + M.q*y
def snd (x y : R) := M.u*x + M.v*y
def det := M.p*M.v - M.q*M.u

def comp : BasisMap R :=
  ⟨M.fst N.p N.u, M.fst N.q N.v, M.snd N.p N.u, M.snd N.q N.v⟩

theorem det_comp : (M.comp N).det = M.det*N.det := by
  simp only [comp, det, fst, snd]
  ring

theorem fst_comp (x y : R) :
    (M.comp N).fst x y = M.fst (N.fst x y) (N.snd x y) := by
  simp only [comp, fst, snd]
  ring

theorem snd_comp (x y : R) :
    (M.comp N).snd x y = M.snd (N.fst x y) (N.snd x y) := by
  simp only [comp, fst, snd]
  ring
end BasisMap

def quad (U V W x y : R) := U*x^2 - V*x*y + W*y^2
def polar (U V W x y z w : R) := 2*U*x*z - V*(x*w + y*z) + 2*W*y*w

theorem area (U V W x y z w : R) :
    polar U V W x y z w ^ 2 - 4 * quad U V W x y * quad U V W z w =
    (V^2 - 4*U*W) * (x*w - z*y)^2 := by
  unfold polar quad
  ring

namespace Cubic
variable (F : Cubic R) (M : BasisMap R)

def eval (x y : R) := F.A*x^3 + 3*F.B*x^2*y + 3*F.C*x*y^2 + F.D*y^3
def U := F.B^2 - F.A*F.C
def V := F.A*F.D - F.B*F.C
def W := F.C^2 - F.B*F.D
def H := quad F.U F.V F.W
def delta := F.V^2 - 4*F.U*F.W
def disc := (3*F.B)^2*(3*F.C)^2 - 4*F.A*(3*F.C)^3 -
  4*(3*F.B)^3*F.D - 27*F.A^2*F.D^2 + 18*F.A*(3*F.B)*(3*F.C)*F.D

def change : Cubic R :=
  ⟨F.eval M.p M.u,
   F.A*M.p^2*M.q + F.B*(M.p^2*M.v + 2*M.p*M.q*M.u) +
     F.C*(M.q*M.u^2 + 2*M.p*M.u*M.v) + F.D*M.u^2*M.v,
   F.A*M.p*M.q^2 + F.B*(M.q^2*M.u + 2*M.p*M.q*M.v) +
     F.C*(M.p*M.v^2 + 2*M.q*M.u*M.v) + F.D*M.u*M.v^2,
   F.eval M.q M.v⟩

set_option maxHeartbeats 1500000

theorem eval_change (x y : R) :
    (F.change M).eval x y = F.eval (M.fst x y) (M.snd x y) := by
  simp only [change, eval, BasisMap.fst, BasisMap.snd]
  ring

theorem U_change : (F.change M).U = M.det^2 * F.H M.p M.u := by
  simp only [change, eval, H, quad, U, V, W, BasisMap.det]
  ring

theorem V_change : (F.change M).V =
    -(M.det^2 * polar F.U F.V F.W M.p M.u M.q M.v) := by
  simp only [change, eval, polar, U, V, W, BasisMap.det]
  ring

theorem W_change : (F.change M).W = M.det^2 * F.H M.q M.v := by
  simp only [change, eval, H, quad, U, V, W, BasisMap.det]
  ring

theorem H_change (x y : R) :
    (F.change M).H x y = M.det^2 * F.H (M.fst x y) (M.snd x y) := by
  simp only [H, U_change, V_change, W_change, quad, polar, BasisMap.fst, BasisMap.snd]
  ring

theorem delta_change : (F.change M).delta = M.det^6 * F.delta := by
  rw [delta, U_change, V_change, W_change]
  calc
    _ = M.det^4 * (polar F.U F.V F.W M.p M.u M.q M.v ^ 2 -
      4 * quad F.U F.V F.W M.p M.u * quad F.U F.V F.W M.q M.v) := by unfold H; ring
    _ = _ := by rw [area]; unfold delta BasisMap.det; ring

theorem disc_formula : F.disc = -27 * F.delta := by
  unfold disc delta U V W
  ring

theorem disc_change : (F.change M).disc = M.det^6 * F.disc := by
  rw [disc_formula, delta_change, disc_formula]
  ring

def J := 2*F.B^3 - 3*F.A*F.B*F.C + F.A^2*F.D

theorem syzygy : F.J^2 = 4*F.U^3 + F.delta*F.A^2 := by
  unfold J delta U V W
  ring

end Cubic
end SFC3
