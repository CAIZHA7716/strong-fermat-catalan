import Cubic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace SFC3.Lattice

structure Row where
  r : ℤ
  s : ℤ
  m : ℤ

def Row.Primitive (R : Row) : Prop := ∃ a b c : ℤ, a*R.r+b*R.s+c*R.m = 1
def Row.holds (R : Row) (x y : ℤ) : Prop := R.m ∣ R.r*x+R.s*y

theorem Row.primitive_unit {R : Row} (h : R.r = 1 ∨ R.r = -1 ∨ R.s = 1 ∨ R.s = -1) :
    R.Primitive := by
  rcases h with h|h|h|h
  · exact ⟨1,0,0,by simp [h]⟩
  · exact ⟨-1,0,0,by simp [h]⟩
  · exact ⟨0,1,0,by simp [h]⟩
  · exact ⟨0,-1,0,by simp [h]⟩

theorem Row.det_dvd {R : Row} {x y u v : ℤ} (hr : R.Primitive)
    (hz : R.holds x y) (hw : R.holds u v) : R.m ∣ x*v-u*y := by
  obtain ⟨a,b,c,e⟩ := hr
  obtain ⟨i,hi⟩ := hz
  obtain ⟨j,hj⟩ := hw
  refine ⟨a*(i*v-j*y) + b*(x*j-u*i) + c*(x*v-u*y),?_⟩
  linear_combination -(x*v-u*y)*e + (a*v-b*u)*hi + (b*x-a*y)*hj

variable {ι : Type*} {R : ι → Row} {P : BasisMap ℤ} {x y X Y : ℤ}

structure Good (R : ι → Row) : Prop where
  pos : ∀ i, 0 < (R i).m
  prim : ∀ i, (R i).Primitive
  cop : Pairwise (fun i j => IsCoprime (R i).m (R j).m)

def InL (R : ι → Row) (x y : ℤ) := ∀ i, (R i).holds x y
def volume [Fintype ι] (R : ι → Row) : ℤ := ∏ i, (R i).m

structure Columns (R : ι → Row) (P : BasisMap ℤ) : Prop where
  left : InL R P.p P.u
  right : InL R P.q P.v

theorem Columns.combine (h : Columns R P) (X Y : ℤ) :
    InL R (P.fst X Y) (P.snd X Y) := by
  intro i
  obtain ⟨a,ha⟩ := h.left i
  obtain ⟨b,hb⟩ := h.right i
  refine ⟨a*X+b*Y,?_⟩
  unfold BasisMap.fst BasisMap.snd
  linear_combination X*ha + Y*hb

theorem primitive_coordinates (P : BasisMap ℤ)
    (h : Int.gcd (P.fst X Y) (P.snd X Y) = 1) : Int.gcd X Y = 1 := by
  obtain ⟨a,b,e⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h
  apply Int.isCoprime_iff_gcd_eq_one.mp
  refine ⟨a*P.p+b*P.u,a*P.q+b*P.v,?_⟩
  unfold BasisMap.fst BasisMap.snd at e
  linear_combination e

variable [Fintype ι]

theorem Good.pos_volume (h : Good R) : 0 < volume R :=
  Finset.prod_pos (fun i _ => h.pos i)

theorem Good.det_dvd (h : Good R) (hz : InL R x y) (hw : InL R X Y) :
    volume R ∣ x*Y-X*y :=
  Fintype.prod_dvd_of_coprime h.cop (fun i => Row.det_dvd (h.prim i) (hz i) (hw i))

structure Certificate (R : ι → Row) (P : BasisMap ℤ) : Prop extends Columns R P where
  det : |P.det| = volume R

theorem Certificate.rebase (h : Certificate R P) (N : BasisMap ℤ) (hn : |N.det| = 1) :
    Certificate R (P.comp N) := by
  refine ⟨⟨h.combine N.p N.u,h.combine N.q N.v⟩,?_⟩
  rw [BasisMap.det_comp,abs_mul,h.det,hn,mul_one]

theorem Certificate.swap (h : Certificate R P) :
    Certificate R (P.comp ⟨0,1,1,0⟩) :=
  h.rebase _ (by norm_num [BasisMap.det])

theorem Certificate.shear (h : Certificate R P) (k : ℤ) :
    Certificate R (P.comp ⟨1,k,0,1⟩) :=
  h.rebase _ (by simp [BasisMap.det])

theorem Certificate.nonzero (h : Certificate R P) (hr : Good R) : P.det ≠ 0 :=
  abs_pos.mp (h.det.symm ▸ hr.pos_volume)

theorem Certificate.cramer (h : Certificate R P) (hr : Good R) (hz : InL R x y) :
    P.det ∣ x*P.v-P.q*y ∧ P.det ∣ P.p*y-x*P.u := by
  rw [← abs_dvd,← abs_dvd P.det,h.det]
  exact ⟨hr.det_dvd hz h.right,hr.det_dvd h.left hz⟩

def Represents (P : BasisMap ℤ) (x y : ℤ) (z : ℤ × ℤ) : Prop :=
  P.fst z.1 z.2 = x ∧ P.snd z.1 z.2 = y

theorem cramer_eq {z : ℤ × ℤ} (h : Represents P x y z) :
    x*P.v-P.q*y = P.det*z.1 ∧ P.p*y-x*P.u = P.det*z.2 := by
  rw [← h.1,← h.2]
  unfold BasisMap.det BasisMap.fst BasisMap.snd
  constructor <;> ring

theorem Certificate.basis_iff (h : Certificate R P) (hr : Good R) :
    InL R x y ↔ ∃! z : ℤ × ℤ, Represents P x y z := by
  constructor
  · intro hz
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h.cramer hr hz
    have hn := h.nonzero hr
    refine ⟨(a,b),?_,?_⟩
    · change P.p*a+P.q*b = x ∧ P.u*a+P.v*b = y
      constructor <;> apply mul_left_cancel₀ hn
      · unfold BasisMap.det at *
        linear_combination -P.p*ha - P.q*hb
      · unfold BasisMap.det at *
        linear_combination -P.u*ha - P.v*hb
    · intro w hw
      have eq := cramer_eq hw
      exact Prod.ext (mul_left_cancel₀ hn (eq.1.symm.trans ha))
        (mul_left_cancel₀ hn (eq.2.symm.trans hb))
  · rintro ⟨z,hz,_⟩
    rw [← hz.1,← hz.2]
    exact h.combine _ _

theorem Certificate.primitive_iff (h : Certificate R P) (hr : Good R)
    (hp : Int.gcd x y = 1) :
    InL R x y ↔ ∃! z : ℤ × ℤ, Represents P x y z ∧ Int.gcd z.1 z.2 = 1 := by
  constructor
  · intro hz
    obtain ⟨z,he,hu⟩ := (h.basis_iff hr).mp hz
    refine ⟨z,⟨he,primitive_coordinates P ?_⟩,fun w hw => hu w hw.1⟩
    rwa [he.1,he.2]
  · rintro ⟨z,⟨he,_⟩,_⟩
    rw [← he.1,← he.2]
    exact h.combine _ _

end SFC3.Lattice
