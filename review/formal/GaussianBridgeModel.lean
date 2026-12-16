import SumComparison
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A single algebraic mark on the Gaussian D-cover. The archimedean
ellipsoid is evaluated on a scaled row, before any estimate of the height.
All signs and all conjugate embeddings have the same contribution. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.Gauss
open Mark Complex
open scoped ComplexConjugate

def B {K : Type} [CommRing K] (x z : ℕ) (ι : K) := (z:K)^3+ι*x
def C {K : Type} [CommRing K] (x z : ℕ) (ι : K) := (z:K)^3-ι*x

theorem bc {K : Type} [CommRing K] {x y z : ℕ} {ι : K} (hi : ι^2 = -1)
    (he : x^2+z^6=y^5) : B x z ι * C x z ι = (↑(y^5:ℕ):K) := by
  have h : (x:K)^2+z^6=(↑(y^5:ℕ):K) := by rw [← he,Nat.cast_add,Nat.cast_pow,Nat.cast_pow]
  unfold B C
  linear_combination h - (x:K)^2*hi

theorem bc_sum {K : Type} [CommRing K] (x z : ℕ) (ι : K) :
    B x z ι+C x z ι=2*(z:K)^3 := by unfold B C;ring

theorem i_sq : I^2 = -1 := by rw [pow_two,I_mul_I]

theorem zeta {ζ : ℂ} (h : ζ^2+ζ+1=0) : standard ζ := by
  have h3 : ζ^3=1 := by linear_combination (ζ-1)*h
  have hu : ‖ζ‖=1 := by
    apply (show Odd 3 by decide).pow_inj.mp
    rw [← norm_pow,h3,norm_one,one_pow]
  have hp : ζ * conj ζ = 1 := by rw [mul_conj,normSq_eq_norm_sq,hu,one_pow,ofReal_one]
  refine ⟨h,?_⟩
  linear_combination ζ^2*hp - conj ζ*h3

structure Point (x z : ℕ) where
  ζ : ℂ
  r : ℂ
  l : ℂ
  m : ℂ
  hz : standard ζ
  hf : GaussFiber x z r
  hl : l^3=1+r
  hm : m^3=1-r

variable {x y z : ℕ}

theorem C_ne (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5) :
    C x z I ≠ 0 := by
  have h : (↑(y^5:ℕ):ℂ)≠0 := by exact_mod_cast hp.2.1.ne'
  rw [← bc i_sq he] at h
  exact right_ne_zero_of_mul h

theorem point_exists (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5) :
    Nonempty (Point x z) := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3:ℂ) (by decide : 0<2)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-(B x z I)/C x z I) (by decide : 0<2)
  obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq (1+r) (by decide : 0<3)
  obtain ⟨m,hm⟩ := IsAlgClosed.exists_pow_nat_eq (1-r) (by decide : 0<3)
  refine ⟨⟨(s-1)/2,r,l,m,zeta ?_,?_,hl,hm⟩⟩
  · linear_combination (1/4)*hs
  · exact (eq_div_iff (C_ne hp he)).mp hr

def u (P : Point x z) : ℝ := ‖P.l‖^2
def w (P : Point x z) : ℝ := ‖P.m‖^2

theorem unit_r (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (P : Point x z) : ‖P.r‖=1 := by
  have hj : conj (C x z I) = B x z I := by
    simp only [B,C,map_sub,map_pow,map_natCast,map_mul,conj_I,neg_mul,sub_neg_eq_add]
  have h : P.r^2*C x z I= -B x z I := P.hf
  have H := congrArg norm h
  rw [norm_mul,norm_pow,norm_neg,←hj,norm_conj] at H
  have hn := mul_right_cancel₀ (norm_ne_zero_iff.mpr (C_ne hp he))
    (H.trans (one_mul ‖C x z I‖).symm)
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp (by simpa using hn)

theorem roots_ne (hz : 0<z) (P : Point x z) : P.l≠0 ∧ P.m≠0 := by
  have h : P.r^2 ≠ 1 := by
    intro e
    have h0 : P.r^2*C x z I= -B x z I := P.hf
    rw [e,one_mul] at h0
    have h1 : (2:ℂ)*z^3 = 0 := by rw [← bc_sum x z I,h0,add_neg_cancel]
    exact (mul_ne_zero (by norm_num : (2:ℂ)≠0)
      (pow_ne_zero _ (by exact_mod_cast hz.ne' : (z:ℂ)≠0))) h1
  constructor
  · intro h0
    have hl := P.hl
    rw [h0,zero_pow (by decide)] at hl
    exact h (by linear_combination (1-P.r)*hl)
  · intro h0
    have hm := P.hm
    rw [h0,zero_pow (by decide)] at hm
    exact h (by linear_combination (1+P.r)*hm)

theorem mark (hz : 0<z) (P : Point x z) :
    (P.l/P.m)^3*(1-P.r)=1+P.r := by
  rw [div_pow,← P.hm,div_mul_cancel₀ _ (pow_ne_zero 3 (roots_ne hz P).2),P.hl]

theorem cubes (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (P : Point x z) : 0<u P ∧ 0<w P ∧ (u P)^3+(w P)^3=4 := by
  obtain ⟨_,hz⟩ := Sums.bases (by decide) hp.1 hp.2.2.1
  obtain ⟨hl,hm⟩ := roots_ne hz P
  refine ⟨pow_pos (norm_pos_iff.mpr hl) 2,pow_pos (norm_pos_iff.mpr hm) 2,?_⟩
  rw [u,w,pow_right_comm ‖P.l‖,pow_right_comm ‖P.m‖,←norm_pow,←norm_pow P.m,P.hl,P.hm,
    parallelogram_law_with_norm ℂ,unit_r hp he,norm_one]
  norm_num

/-- Squared norm for the fixed ellipsoid, using
2 Q(X,Y)=‖X‖²+‖Y‖²+‖X+Y‖² before the factor 2/√3. -/
def ellipsoid (ζ l m : ℂ) :=
  let X := m-l
  let Y := ζ*m-ζ^2*l
  (‖X‖^2+‖Y‖^2+‖X+Y‖^2) / Real.sqrt 3

theorem metric (ζ l m : ℂ) (h : standard ζ) :
    ellipsoid ζ l m = Real.sqrt 3 * (‖l‖^2+‖m‖^2) := by
  have e : m-l+(ζ*m-ζ^2*l)= -(ζ^2*m-ζ*l) := by linear_combination (m-l)*h.1
  have hc : conj (ζ^2) = ζ := by rw [←h.2,starRingEnd_apply,starRingEnd_apply,star_star]
  have h1 : ‖m-l‖^2+‖ζ*m-ζ^2*l‖^2+‖ζ^2*m-ζ*l‖^2 = 3*(‖l‖^2+‖m‖^2) := by
    apply Complex.ofReal_injective
    simp only [Complex.sq_norm,ofReal_add,ofReal_mul,ofReal_ofNat,← mul_conj]
    simp only [map_sub,map_mul,h.2,hc]
    linear_combination
      (2*(ζ-1)*(m*conj m+l*conj l)-(ζ^2-ζ+1)*(m*conj l+l*conj m))*h.1
  dsimp only [ellipsoid]
  rw [e,norm_neg,h1,div_eq_iff (by positivity : Real.sqrt 3 ≠ 0)]
  linear_combination -(‖l‖^2+‖m‖^2)*(Real.sq_sqrt (by norm_num : (0:ℝ)≤3))

def arch (P : Point x z) := Real.log (ellipsoid P.ζ P.l P.m)/2

theorem arch_eq (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (P : Point x z) : arch P = Real.log 3/4 + Real.log (u P+w P)/2 := by
  obtain ⟨hu,hw,_⟩ := cubes hp he P
  unfold u at hu
  unfold w at hw
  rw [arch,metric P.ζ P.l P.m P.hz,
    Real.log_mul (by positivity) (add_pos hu hw).ne',Real.log_sqrt (by norm_num)]
  unfold u w
  ring

theorem norm_from_cube {a b : ℂ} (h : a^3=b^3) : ‖a‖=‖b‖ := by
  apply (show Odd 3 by decide).pow_inj.mp
  rw [←norm_pow,←norm_pow,h]

theorem same_sides (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (P : Point x z) {r l m : ℂ} (hf : r^2*C x z I= -B x z I)
    (hl : l^3=1+r) (hm : m^3=1-r) :
    ‖l‖^2+‖m‖^2 = u P+w P := by
  have hf' : P.r^2*C x z I= -B x z I := P.hf
  have hr := mul_right_cancel₀ (C_ne hp he) (hf.trans hf'.symm)
  unfold u w
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with e|e
  · rw [e] at hl hm
    rw [norm_from_cube (hl.trans P.hl.symm), norm_from_cube (hm.trans P.hm.symm)]
  · rw [e,← sub_eq_add_neg] at hl
    rw [e,sub_neg_eq_add] at hm
    rw [norm_from_cube (hl.trans P.hm.symm), norm_from_cube (hm.trans P.hl.symm),add_comm]

/-- Stability of the metric under a change of embedding. The image of
i is either i or -i. The two cube roots and the primitive third root
may all change independently. -/
theorem same_arch (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (P : Point x z) {ι ζ r l m : ℂ}
    (hi : ι^2= -1) (hz : ζ^2+ζ+1=0) (hf : r^2*C x z ι= -B x z ι)
    (hl : l^3=1+r) (hm : m^3=1-r) :
    Real.log (ellipsoid ζ l m)/2 = arch P := by
  have eq : ‖l‖^2+‖m‖^2 = u P+w P := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hi.trans i_sq.symm) with h|h
    · subst ι;exact same_sides hp he P hf hl hm
    · subst ι
      have e := congrArg (conj : ℂ → ℂ) hf
      have el := congrArg (conj : ℂ → ℂ) hl
      have em := congrArg (conj : ℂ → ℂ) hm
      simp only [C,B,map_mul,map_sub,map_neg,map_pow,map_add,map_natCast,
        conj_I,neg_neg,map_one] at e el em
      simpa only [norm_conj] using same_sides hp he P (r:=conj r) (l:=conj l) (m:=conj m) e el em
  rw [metric ζ l m (zeta hz),eq,arch,metric _ _ _ P.hz]
  rfl

end FC.Fibre.Gauss
#print axioms FC.Fibre.Gauss.same_arch
#print axioms FC.Fibre.Gauss.metric
#print axioms FC.Fibre.Gauss.arch_eq
#print axioms FC.Fibre.Gauss.point_exists
