import GaussianBridgeJetGlobal
import XJetChoiceBase

/-! Transfer the selected Eisenstein columns to Gaussian coordinates.
The two Gaussian orders are known at the individual place, so no
continuous choice of weights or averaging of flags is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Gauss
open Jet Gain Spectral

variable {K E : Type} [Field K] [Field E] {x y z q : ℕ} {k s : K} {a g : ℝ}
    {v : Gauss.Val K}

def flagWeight (a : ℝ) (l : Bool) := if l then 4*a/25 else 21*a/100
def menu (y q : ℕ) : Choice.Menu :=
  fun l r => 5≤((y^5).factorization q:ℝ) ∧ r=flagWeight ((y^5).factorization q) l

theorem finite_menu (y q : ℕ) : Choice.FiniteMenu (menu y q) := by
  intro l
  exact (Set.finite_singleton (flagWeight ((y^5).factorization q) l)).subset fun _ h => h.2

theorem dscaled {A D t : K} (ht : t≠0) (h : Jet.XDir (t*A) (t*D) k s) :
    Jet.XDir A D k s := by
  refine ⟨right_ne_zero_of_mul h.1,?_⟩
  apply mul_left_cancel₀ ht
  linear_combination h.2

namespace Frame
variable [CharZero K] (f : Frame K x z)

theorem xdir (hz : 0<z) (h : Gauss.XDir f k s) : Jet.XDir f.a f.b k s := by
  apply dscaled (f.m_ne hz)
  rw [←f.X_eq hz,←f.Y_eq hz]
  exact h

theorem ydir (hz : 0<z) (h : Gauss.YDir f k s) : Jet.YDir f.a f.b k s := by
  apply dscaled (f.m_ne hz) (A:=f.b) (D:=f.a)
  rw [←f.X_eq hz,←f.Y_eq hz]
  exact h

theorem short (hz : 0<z) (h : ShortDir f s) : Flag f.ζ f.U false s := by
  rcases h with h|h|h
  · exact Or.inl (f.ydir hz h)
  · exact Or.inr (Or.inl (f.xdir hz h))
  · exact Or.inr (Or.inr (f.xdir hz h))

theorem long (hz : 0<z) (h : LongDir f s) : Flag f.ζ f.U true s := by
  rcases h with h|h|h
  · exact Or.inl (f.ydir hz h)
  · exact Or.inr (Or.inl (f.xdir hz h))
  · exact Or.inr (Or.inr (f.xdir hz h))

theorem ratio (hz : 0<z) (h : (f.X≠0 ∧ s*f.X=f.Y) ∨ (f.Y≠0 ∧ s*f.Y=f.X)) :
    Jet.Row f.ζ (f.ζ^2) f.U s := by
  rw [f.X_eq hz,f.Y_eq hz] at h
  rcases h with h|h
  · left
    exact mul_left_cancel₀ (f.m_ne hz) ((mul_left_comm _ _ _).trans h.2)
  · right
    exact mul_left_cancel₀ (f.m_ne hz) ((mul_left_comm _ _ _).trans h.2)

theorem from_columns (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (p : PlacesData K (y^5) (z^6)) (hq : q.Prime) (hv : Gauss.At v q)
    {j : Lift v E} (hr : Jet.Columns j d5 q f.ζ (f.ζ^2) f.U (menuAt p (menu y) q) g) :
    Gauss.Columns f v q g := by
  have hz := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  refine ⟨E,_,j,fun _ s hs hc => hr.zero s (f.ratio hz hs) hc,?_⟩
  intro _ _ m hm
  have hfull := full_order hp he f.hi hv hq
  have ok (e : ((y^5).factorization q:ℝ)=m) (l : Bool) :
      menuAt p (menu y) q l (flagWeight m l) := by
    have hf : q∈p.p.S := by
      apply p.p.left
      apply Nat.mem_primeFactors.mpr
      refine ⟨hq,?_,hp.2.1.ne'⟩
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_dvd h,Nat.cast_zero] at e
      linarith only [e,hm]
    rw [menuAt,ite_eq_left hf,menu,e]
    exact ⟨hm,rfl⟩
  constructor
  · intro hb s hs hc
    have e : ((y^5).factorization q:ℝ)=m := by
      rcases hfull with h|h <;> linarith only [h.1,hb,hm]
    exact hr.pos false s _ (f.short hz hs) (hc.down (by linarith)) (by linarith) (ok e false)
  · intro hc s hs hd
    have e : ((y^5).factorization q:ℝ)=m := by
      rcases hfull with h|h <;> linarith only [h.2,hc,hm]
    exact hr.pos true s _ (f.long hz hs) (hd.down (by linarith)) (by linarith) (ok e true)

end Frame
end FC.Fibre.Gauss
#print axioms FC.Fibre.Gauss.Frame.from_columns
