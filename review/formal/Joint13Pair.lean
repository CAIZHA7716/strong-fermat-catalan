import Joint13Kernel

/-! A determinant estimate avoids changing the order of readings.
Let G be a first upper pivot output. For a column attaining the next
pivot let β be its second coordinate at that slot. The vanishing
first output of this second column forces Gβ to contain the common
factor. This improves the sum of the two upper pivots. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Thirteen
open Jet Fibre.ATG.Local FC.Positive
variable {A E : Type} [CommRing A] [Field E] {q : ℕ} {v : Val E}
    {p : Period A q v} {r : Chart p} {x : ℚ} {c d : ℝ}
    {M : Pattern} {t : Template q}

def full (t : Template q) (M : Pattern) (k j : ℕ) (x : ℚ) :=
  t.shift M k j x + (q:ℝ)^k*(x:ℝ)/2

theorem product_bound {G C D T a b a' b' s : E} {m n f z : ℝ}
    (hG : Eqv v G m) (hH : Eqv v (C+D*b') n)
    (hg : Ge v G c) (hc : Ge v C z) (hd : Ge v D d) (ht : Ge v T f)
    (ha : Ge v a 0) (hb : Ge v b 0) (ha' : Ge v a' 0) (hb' : Ge v b' 0)
    (he : G=s*b+T*a) (hk : s*b'+T*a'=0) : min (c+z) (f+d)≤m+n := by
  have hdet : G*b'=T*(a*b'-a'*b) := by
    rw [he]
    linear_combination b*hk
  have hmin : Ge v (a*b'-a'*b) 0 := by
    simpa only [add_zero] using (ha.mul hb').sub (ha'.mul hb)
  have hval : Ge v (G*b') f := by
    rw [hdet]
    simpa only [add_zero] using ht.mul hmin
  have hl : Ge v (G*(C+D*b')) (min (c+z) (f+d)) := by
    rw [show G*(C+D*b')=G*C+G*b'*D by ring]
    exact ((hg.mul hc).down (min_le_left _ _)).add ((hval.mul hd).down (min_le_right _ _))
  exact WithTop.coe_le_coe.mp (hl.trans_eq (hG.mul hH))

namespace Zone
variable (h : Zone r x c) (ht : r.Represents t) (hm : M∈patterns)

include h ht hm in
theorem low (hn : 0<M.1) : (x:ℝ)≤full t M 0 0 x := by
  obtain ⟨a,b,_,he⟩ := ht.attain hm (k:=0) (by decide) hn h.left
  exact WithTop.coe_le_coe.mp ((h.lower a b).trans_eq he)

variable [IsDomain A]

include h ht hm in
theorem first_column (hn : 0<M.1) (hu : 0<M.2.1) :
    ∃ a b : E, Ge v a 0 ∧ Ge v b 0 ∧
      Eqv v ((r.Y-r.Y^q)*b+factor p x*a) (full t M 1 0 x) := by
  obtain ⟨a,b,hp,he⟩ := ht.attain hm (k:=1) (by decide) hu h.left
  obtain ⟨d,hd,hh⟩ := h.upper_formula (hp 0 (by decide) hn).1
  change Eqv v (p.θ (r.row 1 (p.shift x*a) b)) _ at he
  rw [hh] at he
  exact ⟨d,up p b,hd,p.integral _,he⟩

include h ht hm in
theorem first (hn : 0<M.1) (hu : 0<M.2.1) : c≤full t M 1 0 x := by
  obtain ⟨a,b,ha,hb,hg⟩ := h.first_column ht hm hn hu
  exact WithTop.coe_le_coe.mp ((h.first_floor ha hb).trans_eq hg)

include h ht hm in
theorem second_column (hn : 0<M.1) (hu : M.2.1=2) :
    ∃ a b C : E, Ge v a 0 ∧ Ge v b 0 ∧ Ge v C ((q:ℝ)*x) ∧
      (r.Y-r.Y^q)*b+factor p x*a=0 ∧ Eqv v (C+r.D*b) (full t M 1 1 x) := by
  have hj : 1<arity M 1 := show 1<M.2.1 from by omega
  obtain ⟨a,b,hp,he⟩ := ht.attain hm (k:=1) (by decide) hj h.left
  obtain ⟨d,hd,hh⟩ := h.upper_formula (hp 0 (by decide) hn).1
  simp only [Chart.layer,one_ne_zero,ite_false] at he
  obtain ⟨C,hC,hH⟩ := he
  rw [hC,map_mul,p.zero,zero_mul] at hh
  exact ⟨d,up p b,p.θ C,hd,p.integral _,h.coeff_floor hC,hh.symm,hH⟩

include h ht hm in
theorem pair (hn : 0<M.1) (hu : M.2.1=2) (hd : Ge v r.D d) :
    (q:ℝ)*x+min c (1+d) ≤ full t M 1 0 x + full t M 1 1 x := by
  obtain ⟨a,b,ha,hb,hg⟩ := h.first_column ht hm hn (by omega)
  obtain ⟨a',b',C,ha',hb',hc,hk,hH⟩ := h.second_column ht hm hn hu
  have hmin := product_bound hg hH (h.first_floor ha hb) hc hd h.factor_val.ge
    ha hb ha' hb' rfl hk
  rw [← min_add_add_left,add_comm ((q:ℝ)*x) c,← add_assoc]
  exact hmin

end Zone
end FC.Thirteen
#print axioms FC.Thirteen.product_bound
#print axioms FC.Thirteen.Zone.pair
