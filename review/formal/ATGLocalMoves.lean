import ATGLocalKernel

/-! H, pivot lemma: inclusion of actual shifted columns and common
translation. These yield the extension to real weights by the existing
rational template construction, simultaneously for all used patterns. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet FC.Positive
variable {A E : Type} [CommRing A] [Field E] {q k j : ℕ} {v : Val E}
    {p : Period A q v}

theorem Period.shift_dvd (p : Period A q v) {x y d : ℚ}
    (hx : 0≤x) (hy : 0≤y) (hd : 0≤d) (h : x≤d+y) :
    p.shift x ∣ p.shift d*p.shift y := by
  apply p.divide (p.brShift x hx) (p.mul (p.brShift d hd) (p.brShift y hy))
  rw [map_mul,show v (p.θ (p.shift x))=↑(x:ℝ) from p.order x hx,
    show v (p.θ (p.shift d)*p.θ (p.shift y))=↑((d:ℝ)+y) from (p.order _ hd).mul (p.order _ hy),
    WithTop.coe_le_coe]
  exact_mod_cast h

namespace Chart
variable (r : Chart p) (M : Pattern) (k j : ℕ)

theorem shrink (u w u' w' : ℚ) (hu : u≤u') (hw : w≤w') :
    r.values M k j u' w' ⊆ r.values M k j u w := by
  let d := min u' w'-min u w
  have hd : 0≤d := sub_nonneg.mpr (min_le_min hu hw)
  have scale {a : A} {x y : ℚ} (hx : min u w≤x) (hy : min u' w'≤y)
      (h : x≤y) (ha : p.shift (y-min u' w') ∣ a) :
      p.shift (x-min u w) ∣ p.shift d*a :=
    dvd_trans (p.shift_dvd (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) hd
      (by unfold d;linarith only [h])) (mul_dvd_mul_left _ ha)
  rintro m ⟨a,b,ha,hb,hk,hl⟩
  refine ⟨p.shift d*a,p.shift d*b,scale (min_le_left _ _) (min_le_left _ _) hu ha,
    scale (min_le_right _ _) (min_le_right _ _) hw hb,hk.mul _,?_⟩
  have he : Eqv v (p.θ (p.fr k (p.shift d))) ((q:ℝ)^k*d) := by
    rw [p.mapped (p.brShift d hd)]
    simpa only [Nat.cast_pow] using (p.order d hd).pow (q^k)
  convert hl.mul he using 1
  rw [show d=min u' w'-min u w by rfl,Rat.cast_sub]
  ring

theorem translate (u w t : ℚ) :
    r.values M k j (u+t) (w+t) =
      (fun x : ℝ => x+(q:ℝ)^k*t) '' r.values M k j u w := by
  ext x
  simp only [values,Set.mem_ofPred_eq,min_add_add_right,add_sub_add_right_eq_sub,Rat.cast_add]
  constructor
  · rintro ⟨a,b,ha,hb,hk,hl⟩
    refine ⟨x-(q:ℝ)^k*t,⟨a,b,ha,hb,hk,?_⟩,by ring⟩
    convert hl using 1
    ring
  rintro ⟨y,⟨a,b,ha,hb,hk,hl⟩,rfl⟩
  refine ⟨a,b,ha,hb,hk,?_⟩
  convert hl using 1
  ring

def lattice {f : ℚ → ℚ → ℝ} (h : ∀ u w, IsLeast (r.values M k j u w) (f u w)) :
    Lattice q k f where
  values := r.values M k j
  least := h
  shrink := r.shrink M k j
  translate := r.translate M k j

def Represents (t : Template q) :=
  ∀ M∈patterns, ∀ k≤2, ∀ j<arity M k, ∀ u w,
    IsLeast (r.values M k j u w) (t.pivot M k j u w)

def Minima :=
  ∀ M∈patterns, ∀ k≤2, ∀ j<arity M k, ∀ u w, ∃ x,
    IsLeast (r.values M k j u w) x

theorem template (h : r.Minima) : ∃ t : Template q, r.Represents t := by
  classical
  let pivot (M : Pattern) (k j : ℕ) (u w : ℚ) :=
    if hh : M∈patterns ∧ k≤2 ∧ j<arity M k then
      Classical.choose (h M hh.1 k hh.2.1 j hh.2.2 u w) else (q:ℝ)^k*u
  have least (M) (hm : M∈patterns) (k) (hk : k≤2) (j) (hj : j<arity M k) (u w) :
      IsLeast (r.values M k j u w) (pivot M k j u w) := by
    unfold pivot
    rw [dite_eq_left (show M∈patterns ∧ k≤2 ∧ j<arity M k from ⟨hm,hk,hj⟩)]
    exact Classical.choose_spec _
  have moves (M : Pattern) (k j : ℕ) (hk : k≤2) (hj : j<arity M k) :
      Moves q k (pivot M k j) := by
    by_cases hm : M∈patterns
    · exact (r.lattice M k j (least M hm k hk j hj)).moves
    constructor
    · intro a b a' b' ha _
      simp only [pivot,hm,false_and,dite_false]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (by positivity)
    intro a b t
    simp [pivot,hm,mul_add]
  exact ⟨⟨pivot,moves⟩,least⟩

end Chart
end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.Chart.shrink
#print axioms FC.Fibre.ATG.Local.Chart.translate
#print axioms FC.Fibre.ATG.Local.Chart.template
