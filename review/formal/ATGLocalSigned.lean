import ATGLocalActual

/-! Signed rational shifts in a common first thickening. A negative
shift uses the inverse of an integral bracket. All these brackets
are units in the quotient because their residue is nonzero. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet
variable {A C E : Type} [CommRing A] [CommRing C] [Field E] {q : ℕ}
    {v : Val E} {p : Period A q v}

theorem extract_value {x y : E} {m n : ℝ} (h : Eqv v (x*y) m)
    (hy : Eqv v y n) : Eqv v x (m-n) := by
  have ht := h.mul hy.inv
  rwa [mul_inv_cancel_right₀ hy.ne,← sub_eq_add_neg] at ht

namespace Period
def num (p : Period A q v) (d : ℚ) := p.shift (max d 0)
def den (p : Period A q v) (d : ℚ) := p.shift (max (-d) 0)
end Period

namespace Thick
variable (T : Thick p C)

def emb (k : ℕ) := T.ι.comp (p.fr k)

theorem shift_value (k : ℕ) {d : ℚ} (hd : 0≤d) :
    Eqv v (T.res (T.emb k (p.shift d))) ((q:ℝ)^k*d) := by
  rw [emb,RingHom.comp_apply,T.agree,p.mapped (p.brShift d hd)]
  simpa only [Nat.cast_pow] using (p.order d hd).pow (q^k)

def signed (d : ℚ) (k : ℕ) : C :=
  T.emb k (p.num d)*Ring.inverse (T.emb k (p.den d))

theorem den_unit (d : ℚ) (k : ℕ) : IsUnit (T.emb k (p.den d)) :=
  T.unit (T.shift_value k (le_max_right (-d) 0)).ne

theorem signed_mul (d : ℚ) (k : ℕ) : T.signed d k*T.emb k (p.den d)=T.emb k (p.num d) :=
  Ring.inverse_mul_cancel_right _ _ (T.den_unit d k)

theorem signed_value (d : ℚ) (k : ℕ) :
    Eqv v (T.res (T.signed d k)) ((q:ℝ)^k*d) := by
  have h : Eqv v (T.res (T.signed d k)*T.res (T.emb k (p.den d)))
      ((q:ℝ)^k*(max d 0:ℚ)) := by
    rw [← map_mul,T.signed_mul]
    exact T.shift_value k (le_max_right d 0)
  have he := extract_value h (T.shift_value k (le_max_right (-d) 0))
  rw [← mul_sub,← Rat.cast_sub,show max d 0-max (-d) 0=d by cases le_total d 0 <;>
    simp [max_def] <;> split_ifs <;> linarith] at he
  exact he

theorem scaled_cut {u : C} (hu : T.res u≠0) (X : C) (n : ℕ) :
    T.cut (u*X) n ↔ T.cut X n := by
  have h : u*X=0 ↔ X=0 :=
    ⟨fun he => (T.unit hu).mul_left_cancel (he.trans (mul_zero _).symm),fun he => by rw [he,mul_zero]⟩
  simp only [cut,h,map_mul,mul_eq_zero,hu,false_or]

theorem scaled_read {u : C} {d : ℝ} (hu : Eqv v (T.res u) d) (X : C) (j : ℕ) (m : ℝ) :
    (∃ x, T.read (u*X) j x ∧ Eqv v x m) ↔
    (∃ x, T.read X j x ∧ Eqv v x (m-d)) := by
  constructor
  · rintro ⟨x,⟨y,hy,rfl⟩,hx⟩
    obtain ⟨z,hz⟩ := isUnit_iff_exists_inv'.mp (T.unit hu.ne)
    refine ⟨_,⟨z*y,?_,rfl⟩,?_⟩
    · rw [show (T.ι p.ξ)^j*(z*y)=z*((T.ι p.ξ)^j*y) by ring,
        ← hy,← mul_assoc,hz,one_mul]
    apply extract_value _ hu
    rw [← map_mul,show z*y*u=z*u*y by ring,hz,one_mul]
    exact hx
  rintro ⟨x,⟨y,hy,rfl⟩,hx⟩
  refine ⟨_,⟨u*y,by rw [hy];ring,rfl⟩,?_⟩
  rw [map_mul]
  simpa only [add_sub_cancel] using hu.mul hx

end Thick
end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.Thick.signed_value
#print axioms FC.Fibre.ATG.Local.Thick.scaled_read
