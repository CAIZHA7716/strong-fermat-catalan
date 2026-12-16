import ATGMarkMix

/-! Homogeneity and attainment of the base minimum yield the full principal lattice. The zero condition on the joint image is the intersection of the component kernels. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Matrix Finset

namespace Joint
variable {E : Type} [Field E] {e : ℕ} {v : Val E}
variable {A L : Type} [CommRing A] [CommRing L] {x a : ℝ}
variable {W : Type} [SMul A W]
    {t : Request A L v W} {S : Set W}

def Stable (A : Type) [SMul A W] (S : Set W) := ∀ c : A,∀ w∈S,c • w∈S

def Homog (t : Request A L v W) := ∀ c : A,∀ w,t.f (c • w)=t.f w*t.p.σ c

theorem cut_stable (hs : Stable A S) (ht : Homog t) : Stable A (t.cut S) := by
  intro c z hz
  exact ⟨hs c z hz.1,by rw [ht];exact dvd_mul_of_dvd_left hz.2 _⟩

def layer (t : Request A L v W) (S : Set W) : Set E :=
  {y | ∃ z∈S,t.p.Read t.k (t.f z) y}

theorem layer_eq (hs : Stable A S) (ht : Homog t) (h : IsLeast (t.values S) a) :
    ∃ r : E,Eqv v r a ∧ layer t S={y | ∃ x,Ge v x 0 ∧ r*x=y} := by
  obtain ⟨w,hw,r,hr,ha⟩ := h.1
  refine ⟨r,ha,?_⟩
  ext y
  constructor
  · rintro ⟨z,hz,hy⟩
    by_cases he : y=0
    · exact ⟨0,by simp [Ge],by simp [he]⟩
    obtain ⟨b,hb⟩ := Jet.finite v he
    have hi := h.2 (show b∈t.values S from ⟨z,hz,y,hy,hb⟩)
    exact ⟨y/r,(hb.div ha).ge.down (sub_nonneg.mpr hi),mul_div_cancel₀ y ha.ne⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨c,hc⟩ := t.p.e.lift x hx
  refine ⟨c • w,hs c _ hw,?_⟩
  rw [ht,←hc,←t.p.compat]
  exact hr.right _

def copies (e : ℕ) (S : Set W) : Set (Fin e → W) := {y | ∀ i,y i∈S}

namespace Change
variable (b : Change A L v e x)
def Reads (t : Request A L v W) (z : Fin e → W) (y : V e E) :=
  ∃ u : V e E,(∀ i,t.p.Read t.k (t.f (z i)) (u i)) ∧ b.mapAt t.p t.k *ᵥ u=y

def cut (t : Request A L v W) (V : Set (Fin e → W)) :=
  {z | z∈V ∧ b.Reads t z 0}

def jointImage (t : Request A L v W) (X : Set (Fin e → W)) :=
  {y | ∃ z∈X,b.Reads t z y}

omit [SMul A W] in
theorem cut_eq [IsDomain L] (t : Request A L v W) (S : Set W) :
    b.cut t (copies e S)=copies e (t.cut S) := by
  ext z
  constructor
  · rintro ⟨hz,u,hu,he⟩
    have h0 : u=0 := b.inj t.p t.k (by rw [he,mulVec_zero])
    subst u
    exact fun i => ⟨hz i,(hu i).next.mpr rfl⟩
  intro h
  exact ⟨fun i => (h i).1,0,fun i => Place.of_dvd (h i).2,mulVec_zero _⟩

end Change

end Joint

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Joint.layer_eq
#print axioms FC.Fibre.ATG.H.Power.Joint.Change.cut_eq
