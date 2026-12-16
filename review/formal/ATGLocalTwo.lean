import ATGLocalMoves

/-! A two-column generating set survives a single reading. We use only
the valuation-ring image and the principal kernel of the evaluation;
no Noetherian property of the period ring is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet
variable {A E : Type} [CommRing A] [Field E] {v : Val E}

/-- An evaluation with integral image, all integral elements liftable,
and principal kernel. -/
structure Evaluation (A : Type) [CommRing A] {E : Type} [Field E] (v : Val E) where
  θ : A →+* E
  ξ : A
  integral : ∀ a, Ge v (θ a) 0
  lift : ∀ z, Ge v z 0 → ∃ a, θ a=z
  ker : ∀ a, θ a=0 ↔ ξ ∣ a

def Generates (S : Set (A × A)) (x y : A × A) :=
  ∀ z, z∈S ↔ ∃ a b : A, z=a • x+b • y

def Two (S : Set (A × A)) := ∃ x y, Generates S x y

def Reads (e : Evaluation A v) (S : Set (A × A)) (f : A × A → E) :=
  ∀ x∈S, ∀ y∈S, ∀ a b : A, f (a • x+b • y)=e.θ a*f x+e.θ b*f y

variable {e : Evaluation A v} {S : Set (A × A)} {x y : A × A} {f : A × A → E}

theorem Generates.left (h : Generates S x y) : x∈S :=
  (h x).mpr ⟨1,0,by simp⟩

theorem Generates.right (h : Generates S x y) : y∈S :=
  (h y).mpr ⟨0,1,by simp⟩

theorem Generates.swap (h : Generates S x y) : Generates S y x := by
  intro z
  rw [h z]
  constructor <;> rintro ⟨a,b,rfl⟩ <;> exact ⟨b,a,add_comm _ _⟩

theorem Two.ordered (h : Two S) (v : Val E) (f : A × A → E) :
    ∃ x y, Generates S x y ∧ v (f x)≤v (f y) := by
  obtain ⟨x,y,h⟩ := h
  rcases le_total (v (f x)) (v (f y)) with hl|hl
  · exact ⟨x,y,h,hl⟩
  exact ⟨y,x,h.swap,hl⟩

theorem Generates.minimum (h : Generates S x y) (hr : Reads e S f)
    (hl : v (f x)≤v (f y)) {z} (hz : z∈S) : v (f x)≤v (f z) := by
  obtain ⟨a,b,rfl⟩ := (h z).mp hz
  rw [hr x h.left y h.right]
  apply v.map_le_add
  · rw [v.map_mul]
    apply le_add_of_nonneg_left
    exact e.integral a
  rw [v.map_mul]
  exact hl.trans (le_add_of_nonneg_left (e.integral b))

theorem Two.least (h : Two S) (hr : Reads e S f) (hn : ∃ z∈S, f z≠0) (d : ℝ) :
    ∃ m, IsLeast {a : ℝ | ∃ z∈S, Eqv v (f z) (a-d)} m := by
  obtain ⟨x,y,hg,hl⟩ := h.ordered v f
  obtain ⟨z,hz,hn⟩ := hn
  obtain ⟨b,hb⟩ := Jet.finite v hn
  have hx : f x≠0 := by
    intro he
    have hh := hg.minimum hr hl hz
    rw [he,v.map_zero,show v (f z)=↑b from hb] at hh
    exact WithTop.coe_ne_top (top_unique hh)
  obtain ⟨m,hm⟩ := Jet.finite v hx
  refine ⟨m+d,⟨x,hg.left,by simpa only [add_sub_cancel_right] using hm⟩,?_⟩
  rintro a ⟨u,hu,ha⟩
  have hh := hg.minimum hr hl hu
  rw [show v (f x)=↑m from hm,show v (f u)=↑(a-d) from ha,WithTop.coe_le_coe] at hh
  exact (le_sub_iff_add_le.mp hh)

theorem Generates.cut (h : Generates S x y) (hr : Reads e S f)
    (hl : v (f x)≤v (f y)) : Two {z | z∈S ∧ f z=0} := by
  by_cases hx : f x=0
  · refine ⟨x,y,?_⟩
    intro z
    constructor
    · exact fun h' => (h z).mp h'.1
    intro hz
    have hs := (h z).mpr hz
    have hh := h.minimum hr hl hs
    rw [hx,v.map_zero] at hh
    refine ⟨hs,?_⟩
    by_contra hn
    obtain ⟨b,hb⟩ := Jet.finite v hn
    rw [show v (f z)=↑b from hb] at hh
    exact WithTop.coe_ne_top (top_unique hh)
  obtain ⟨m,hm⟩ := Jet.finite v hx
  have hy : Ge v (f y) m := (show v (f x)=↑m from hm).symm.le.trans hl
  have hdiv : Ge v (f y/f x) 0 := by
    rw [div_eq_mul_inv]
    simpa only [add_neg_cancel] using hy.mul hm.inv.ge
  obtain ⟨d,hd⟩ := e.lift _ hdiv
  have he : e.θ d*f x=f y := by rw [hd,div_mul_cancel₀ _ hx]
  have formula (a b : A) : f (a • x+b • y)=e.θ (a+b*d)*f x := by
    rw [hr x h.left y h.right,map_add,map_mul,add_mul,mul_assoc,he]
  refine ⟨e.ξ • x,y-d • x,?_⟩
  intro z
  constructor
  · rintro ⟨hz,h0⟩
    obtain ⟨a,b,rfl⟩ := (h z).mp hz
    rw [formula,mul_eq_zero] at h0
    obtain ⟨c,hc⟩ := (e.ker _).mp (h0.resolve_right hx)
    refine ⟨c,b,?_⟩
    rw [show a=e.ξ*c-b*d by linear_combination hc]
    module
  rintro ⟨c,b,rfl⟩
  rw [show c • e.ξ • x+b • (y-d • x)=(e.ξ*c-b*d) • x+b • y by module]
  refine ⟨(h _).mpr ⟨_,_,rfl⟩,?_⟩
  rw [formula,sub_add_cancel,(e.ker _).mpr (dvd_mul_right _ c),zero_mul]

theorem Two.cut (h : Two S) (hr : Reads e S f) : Two {z | z∈S ∧ f z=0} := by
  obtain ⟨_,_,hg,hl⟩ := h.ordered v f
  exact hg.cut hr hl

end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.Two.least
#print axioms FC.Fibre.ATG.Local.Two.cut
