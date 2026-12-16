import RootSystemGaussField
import RootSystemGaussPermutation

/-! Actual Gaussian conjugation. The automorphism is the restriction
of complex conjugation to the chosen rational normal field. Its action
on prime ideals, not a half-count at each place, is what is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.Gauss.Roots
open Spectral Complex Mark Gain
open scoped ComplexConjugate

variable {x y z : ℕ} (P : Point x z)
  (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)

def flip : Gal(field P/ℚ) :=
  (conjAe.restrictScalars ℚ).restrictNormal (hull (Radicals.poly (entries P)))

theorem flip_value (a : field P) : anchor P (flip P a)=conj (anchor P a) :=
  AlgEquiv.restrictNormal_apply (hull (Radicals.poly (entries P))) (conjAe.restrictScalars ℚ) a

theorem twice : flip P * flip P=1 := by
  apply AlgEquiv.ext
  intro a
  apply (anchor P).injective
  change anchor P (flip P (flip P a))=anchor P a
  rw [flip_value,flip_value,starRingEnd_self_apply]

theorem flip_i : flip P (canonical P hp he).ι= -(canonical P hp he).ι := by
  apply (anchor P).injective
  rw [flip_value,map_neg,(link P hp he).1,conj_I]

theorem conjugation (q t a b : ℕ) :
    Finite.val (field P) q (Finite.rotate (flip P) q t)
        ((a:field P)+(canonical P hp he).ι*b)=
      Finite.val (field P) q t ((a:field P)-(canonical P hp he).ι*b) := by
  have h := Finite.rotate_value q t (flip P) ((a:field P)-(canonical P hp he).ι*b)
  rw [map_sub,map_natCast,map_mul,flip_i,map_natCast,neg_mul,sub_neg_eq_add] at h
  exact h

def system : ChoiceData (field P) x y z P where
  p := Finite.places (field P) (y^5) (z^6)
  f := canonical P hp he
  anchor := anchor P
  link := link P hp he
  σ := Finite.rotate (flip P)
  closed q _ t _ := Finite.rotate_mem q t (flip P)
  involutive q _ t ht := Finite.rotate_involutive q t (flip P) (twice P) ht
  sameWeight q _ t _ := Finite.rotate_mass q t (flip P)
  conjugation q _ t _ := conjugation P hp he q t

def OnRoots := (system P hp he).rows.source
  (Finite.places (field P) (y^5) (z^6)) d5 (menu y) (fun _ => False)

def Source : Prop := ∀ x y z : ℕ, ∀ hp : Primitive (x^2) (y^5) (z^6), ∀ he : x^2+z^6=y^5,
  (¬2∣y^5) → (¬3∣y^5) → ∀ P : Point x z, ¬RationalPoint P.ζ (P.l/P.m) → OnRoots P hp he

theorem realize (src : Source) : Gauss.ChoiceSource := by
  intro x y z hp he h₂ h₃ P hn
  exact ⟨field P,system P hp he,src x y z hp he h₂ h₃ P hn⟩

theorem read (src : Source) : Sums.SourceG := Gauss.readChoice (realize src)

end FC.Fibre.Gauss.Roots
#print axioms FC.Fibre.Gauss.Roots.twice
#print axioms FC.Fibre.Gauss.Roots.conjugation
#print axioms FC.Fibre.Gauss.Roots.system
#print axioms FC.Fibre.Gauss.Roots.read
