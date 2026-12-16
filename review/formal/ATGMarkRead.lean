import ATGMarkActive

/-! A local volume is a discounted sum of actual least values, taking a kernel after each reading. The column update is proved from the evaluation and principal-kernel identities. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet

variable {A L E W : Type} [CommRing A] [CommRing L] [Field E] {v : Val E}

structure Request (A L : Type) [CommRing A] [CommRing L] {E : Type} [Field E]
    (v : Val E) (W : Type) where
  p : Place A L v
  f : W → L
  k : ℕ
  d : ℝ

namespace Request
variable (t : Request A L v W)
def cut (S : Set W) := {z | z∈S ∧ t.p.π^(t.k+1)∣t.f z}
def values (S : Set W) :=
  {x : ℝ | ∃ z∈S, ∃ y, t.p.Read t.k (t.f z) y ∧ Eqv v y x}
end Request

inductive Runs : Set W → List (Request A L v W) → Set W → ℝ → Prop
  | nil (S : Set W) : Runs S [] S 0
  | cons {S U : Set W} {t : Request A L v W} {l : List (Request A L v W)} {x z : ℝ}
    (first : IsLeast (t.values S) x) (rest : Runs (t.cut S) l U z) :
      Runs S (t::l) U (t.d*x+z)

variable {S U Y : Set W} {t : Request A L v W} {l l' : List (Request A L v W)} {x y : ℝ}

theorem Runs.append (h : Runs S l U x) (g : Runs U l' Y y) : Runs S (l++l') Y (x+y) := by
  induction h with
  | nil => simpa
  | cons hp _ ih =>
    rw [List.cons_append,add_assoc]
    exact .cons hp (ih g)

theorem Runs.unique (h : Runs S l U x) (g : Runs S l Y y) : U=Y ∧ x=y := by
  induction h generalizing Y y with
  | nil => cases g;exact ⟨rfl,rfl⟩
  | cons h₁ _ ih =>
    cases g with
    | cons h₂ hg =>
      obtain ⟨he,ha⟩ := ih hg
      exact ⟨he,by rw [h₁.unique h₂,ha]⟩

def adjustCoord {ι : Type} [DecidableEq ι] (i : ι) (ξ : A) (u : ι → A) : ι → A :=
  fun j => if i=j then ξ*u j else u j

theorem adjustCoord_iff {ι : Type} [DecidableEq ι] {i : ι} {ξ : A} {u : ι → A} :
    ξ∣u i ↔ ∃ a, adjustCoord i ξ a=u := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨Function.update u i c,?_⟩
    funext j
    by_cases h : i=j
    · subst j
      simp [adjustCoord,hc]
    simp [adjustCoord,h,Ne.symm h]
  rintro ⟨a,rfl⟩
  simp [adjustCoord]

theorem Request.advance [IsDomain L] {ι : Type} [DecidableEq ι]
    (t : Request A L v W) (φ : (ι → A) → W) (i : ι) {X : E}
    (hx : Eqv v X x) (h : ∀ u, t.p.Read t.k (t.f (φ u)) (X*t.p.e.θ (u i))) :
    IsLeast (t.values (Set.range φ)) x ∧
    t.cut (Set.range φ)=Set.range (φ ∘ adjustCoord i t.p.e.ξ) := by
  constructor
  · constructor
    · exact ⟨_,Set.mem_range_self (fun _ => (1:A)),_,h _,by simpa using hx⟩
    rintro y ⟨_,⟨u,rfl⟩,z,hz,hy⟩
    have he := (h u).unique hz
    rw [←he] at hy
    have hge := hx.ge.mul (t.p.e.integral (u i))
    rw [add_zero,Ge,show v (X*t.p.e.θ (u i))=↑y from hy] at hge
    exact WithTop.coe_le_coe.mp hge
  ext z
  constructor
  · rintro ⟨⟨u,rfl⟩,hu⟩
    rw [(h u).next,mul_eq_zero,or_iff_right hx.ne,t.p.e.ker,adjustCoord_iff] at hu
    obtain ⟨a,rfl⟩ := hu
    exact ⟨a,rfl⟩
  rintro ⟨a,rfl⟩
  refine ⟨⟨_,rfl⟩,?_⟩
  rw [Function.comp_apply,(h _).next,mul_eq_zero,or_iff_right hx.ne,t.p.e.ker,adjustCoord_iff]
  exact ⟨a,rfl⟩

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Runs.unique
#print axioms FC.Fibre.ATG.H.Power.Request.advance
