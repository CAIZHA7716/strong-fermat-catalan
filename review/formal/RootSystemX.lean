import RootSystemXField
import XJetChoices
import NumberFieldFinite

/-! Realize the entire marked X-orbit, with its prescribed signs, in
one finite Galois subfield of the complex numbers. The set of finite
places and all archimedean embeddings are those of this field. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.X.Roots
open Jet Gain Mark Spectral
variable {n A B C : ℕ} (r : Orbit ℂ A B C)

abbrev Labels := Option Bool ⊕ Bool × Bool × Bool

def entries : Labels → ℂ
  | .inl none => r.p.i
  | .inl (some false) => r.p.t
  | .inl (some true) => r.ζ
  | .inr (false,a,b) => r.u a b
  | .inr (true,a,b) => r.μ a b

theorem fourth (h : Input n A B C) (p : Param ℂ A B C) :
    IsIntegral ℚ p.t := by
  apply IsIntegral.of_pow (by decide : 0<4)
  have hc : (C:ℂ)≠0 := by exact_mod_cast h.hp.2.2.1.ne'
  rcases p.ht with e|e
  · rw [(eq_div_iff hc).mpr ((mul_comm _ _).trans e)]
    exact Radicals.div (isIntegral_natCast _) (isIntegral_natCast _)
  · rw [(eq_div_iff hc).mpr ((mul_comm _ _).trans e)]
    exact Radicals.div (isIntegral_natCast _).neg (isIntegral_natCast _)

theorem integral (h : Input n A B C) : ∀ i, IsIntegral ℚ (entries r i) := by
  rintro (i|⟨j,a,b⟩)
  · cases i with
    | none => exact Radicals.square r.p.hi
    | some i =>
      cases i
      · exact fourth h r.p
      · exact Radicals.zeta r.hz
  · have ht := fourth h (r.p.branch a b)
    have h₁ : IsIntegral ℚ (1:ℂ) := isIntegral_one
    apply IsIntegral.of_pow (by decide : 0<3)
    cases j
    · rw [entries,r.hu,Param.R]
      exact Radicals.div ((Radicals.square r.p.hi).mul (h₁.add ht)) (h₁.sub ht)
    · rw [entries,r.hm]
      exact h₁.sub ht

abbrev field := Radicals.field (entries r)
abbrev anchor := Radicals.anchor (entries r)
abbrev value (h : Input n A B C) := Radicals.lift (entries r) (integral r h)

theorem signed {K : Type} [Field K] (φ : K →+* ℂ) {x y : K}
    (h : Signed (φ x) (φ y)) : Signed x y := by
  rcases h with h|h
  · exact .inl (φ.injective h)
  exact .inr (φ.injective (by rw [map_neg];exact h))

def param (h : Input n A B C) : Param (field r) A B C where
  i := value r h (.inl none)
  t := value r h (.inl (some false))
  hi := by
    apply (anchor r).injective
    rw [map_pow,map_neg,map_one]
    exact r.p.hi
  ht := by
    apply signed (anchor r)
    rw [map_mul,map_pow,map_natCast,map_natCast]
    exact r.p.ht
  ha := by
    apply signed (anchor r)
    rw [map_mul,map_sub,map_one,map_pow,map_natCast,map_natCast]
    exact r.p.ha

theorem branch (h : Input n A B C) (a b : Bool) :
    anchor r (((param r h).branch a b).t)=(r.p.branch a b).t := by
  have ei : anchor r (param r h).i=r.p.i := rfl
  have et : anchor r (param r h).t=r.p.t := rfl
  cases a <;> cases b <;> simp [Param.branch,phase,turn,eps,map_mul,map_neg,ei,et]

def canonical (h : Input n A B C) : Orbit (field r) A B C where
  p := param r h
  ζ := value r h (.inl (some true))
  hz := by
    apply (anchor r).injective
    rw [map_add,map_add,map_pow,map_one,map_zero]
    exact r.hz
  u := fun a b => value r h (.inr (false,a,b))
  μ := fun a b => value r h (.inr (true,a,b))
  hu := by
    intro a b
    apply (anchor r).injective
    rw [map_pow,Param.R,map_div₀,map_mul,map_add,map_one,map_sub,branch]
    exact r.hu a b
  hm := by
    intro a b
    apply (anchor r).injective
    rw [map_pow,map_sub,map_one,branch]
    exact r.hm a b

abbrev places := Finite.withExtra (field r) A B C

theorem link (h : Input n A B C) :
    ((canonical r h).system (places r) (Finite.extra _ _ _ _) 0).anchored r :=
  ⟨anchor r,rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩

def OnRoots (h : Input n A B C) :=
  (canonical r h).data.source (places r) f (menu A) (fun _ => False)

def Source : Prop := ∀ n A B C, ∀ h : Input n A B C, ∀ r : Orbit ℂ A B C,
  r.p.i=Complex.I → (∀ i, ¬RationalPoint r.ζ (r.point i).U) → OnRoots r h

theorem realize (src : Source) : X.ChoiceSource := by
  intro n A B C h r hi hn
  exact ⟨field r,canonical r h,places r,Finite.extra _ _ _ _,link r h,src n A B C h r hi hn⟩

theorem read (src : Source) : Cubic.SourceX := X.readChoice (realize src)

end FC.Fibre.X.Roots
#print axioms FC.Fibre.X.Roots.canonical
#print axioms FC.Fibre.X.Roots.link
#print axioms FC.Fibre.X.Roots.read
