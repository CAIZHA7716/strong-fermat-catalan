import ATGLocalEtale

/-! A choice of Teichmüller brackets for the integral elements of
the embedded field. Such a family always exists. Any change of
bracket at a nonzero element gives a multiple of that element in
the first coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet
variable {A C E K : Type} [CommRing A] [CommRing C] [Field E] [Field K]
    {q : ℕ} {v : Val E} {p : Period A q v} {ν : Val K}

structure Coordinates (p : Period A q v) (ν : Val K) where
  φ : K →+* E
  compat : ∀ x, v (φ x)=ν x
  s : ∀ x, Ge ν x 0 → A
  pure : ∀ x hx, p.br (s x hx)
  image : ∀ x hx, p.θ (s x hx)=φ x

namespace Coordinates
variable (m : Coordinates p ν)

def choose (p : Period A q v) (φ : K →+* E) (hc : ∀ x, v (φ x)=ν x) :
    Coordinates p ν := by
  have h (x : K) (hx : Ge ν x 0) : ∃ s, p.br s ∧ p.θ s=φ x :=
    p.lift _ (by unfold Ge; rw [hc]; exact hx)
  exact ⟨φ,hc,fun x hx => Classical.choose (h x hx),
    fun x hx => (Classical.choose_spec (h x hx)).1,
    fun x hx => (Classical.choose_spec (h x hx)).2⟩

theorem zero [IsDomain A] (hz : Ge ν 0 0) : m.s 0 hz=0 := by
  let s := m.s 0 hz
  have h0 : p.θ s=0 := (m.image _ hz).trans (map_zero _)
  have hs : p.br s := m.pure _ _
  obtain ⟨z,hz'⟩ := p.divide (p.mul hs hs) hs (by rw [map_mul,h0,zero_mul])
  by_contra hn
  have he : 1=s*z := mul_left_cancel₀ hn (by rw [mul_one,← mul_assoc];exact hz')
  have h := congrArg p.θ he
  rw [map_one,map_mul,h0,zero_mul] at h
  exact one_ne_zero h

theorem change_bracket {x : K} (hx : Ge ν x 0) (hn : x≠0)
    {s : A} (hs : p.br s) (he : p.θ s=m.φ x) :
    ∃ z, s=m.s x hx+p.ξ*(m.s x hx*z) := by
  obtain ⟨a,rfl⟩ := p.divide (m.pure _ hx) hs (by rw [m.image,he])
  have ha : p.θ a=1 := by
    rw [map_mul,m.image] at he
    exact mul_left_cancel₀ (show m.φ x≠0 by simpa using hn) (by rw [he,mul_one])
  obtain ⟨z,hz⟩ := (p.ker (a-1)).mp (by rw [map_sub,ha,map_one,sub_self])
  exact ⟨z,by linear_combination m.s x hx*hz⟩

variable [NumberField K] (T : Thick p C)

theorem error_exists {x : K} (hx : Ge ν x 0) :
    ∃ d, T.eps d=T.algebraic m.φ x-T.ι (m.s x hx) := by
  rw [← T.exact_iff,map_sub,T.res_algebraic,T.agree,m.image,sub_self]

def coeff (x : K) (hx : Ge ν x 0) : E := Classical.choose (m.error_exists T hx)

theorem expand {x : K} (hx : Ge ν x 0) :
    T.algebraic m.φ x=T.ι (m.s x hx)+T.eps (m.coeff T x hx) := by
  have h : T.eps (m.coeff T x hx)=_ := Classical.choose_spec (m.error_exists T hx)
  rw [h,add_sub_cancel]

theorem coeff_zero [IsDomain A] (hz : Ge ν 0 0) : m.coeff T 0 hz=0 := by
  apply T.inj
  have h := m.expand T hz
  rw [map_zero,m.zero,map_zero,zero_add] at h
  rw [T.eps_zero,h.symm]

theorem compare {x : K} (hx : Ge ν x 0) {s z : A} {d : E}
    (he : s=m.s x hx+p.ξ*z) (hd : T.algebraic m.φ x=T.ι s+T.eps d) :
    m.coeff T x hx=d+p.θ z := by
  rw [m.expand T hx,he,map_add,← T.eps_ξ,add_assoc] at hd
  apply T.inj
  rw [T.eps_add,add_comm (T.eps d)]
  exact add_left_cancel hd

end Coordinates
end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.Coordinates.expand
#print axioms FC.Fibre.ATG.Local.Coordinates.compare
#print axioms FC.Fibre.ATG.Local.Coordinates.change_bracket
