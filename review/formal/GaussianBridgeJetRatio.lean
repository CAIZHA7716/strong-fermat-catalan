import GaussianBridgeJetDet

/-! All coordinates below use one of the six rational flag lines.
Each change of basis has determinant 1 or −1. In the X chart take
(kX−Y)/X and in the Y chart take (kY−X)/Y. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Gauss
open Jet

variable {K : Type} [Field K] {v : Gauss.Val K} {x z q : ℕ}
  {a b a' b' k ω : K} {c d : ℝ}

def Depth (v : Gauss.Val K) (s : K) (c d : ℝ) :=
  Eqv v s c ∧ ∀ {E : Type} [Field E] (j : Lift v E), Diff j s d

def XDir (f : Frame K x z) (k s : K) := f.X≠0 ∧ s*f.X=k*f.X-f.Y
def YDir (f : Frame K x z) (k s : K) := f.Y≠0 ∧ s*f.Y=k*f.Y-f.X
def ShortDir (f : Frame K x z) (s : K) := YDir f 0 s ∨ XDir f (-1) s ∨ XDir f 0 s
def LongDir (f : Frame K x z) (s : K) := YDir f (-2) s ∨ XDir f 1 s ∨ XDir f (-2) s

def ShortChart (f : Frame K x z) (v : Gauss.Val K) (c d : ℝ) :=
  ∃ s : K, ShortDir f s ∧ Depth v s c d
def LongChart (f : Frame K x z) (v : Gauss.Val K) (c d : ℝ) :=
  ∃ s : K, LongDir f s ∧ Depth v s c d

namespace Jets

theorem ratio (hc : 1≤c) (hd : d≤c-1) (hk : Ge v k 0) (e : b'=k*a')
    (hmin : min (v a') (v b')=↑(0:ℝ))
    (hgap : Eqv v (a-a') c) (hm : Eqv v (a*b'-a'*b) c)
    (hjet : ∀ {E : Type} [Field E] (j : Lift v E),
      Diff j a 0 ∧ Diff j a' 0 ∧ Log j (a*b'-a'*b) (-1)) :
    ∃ s : K, (a≠0 ∧ s*a=k*a-b) ∧ Depth v s c d := by
  have hle : v a'≤v b' := by rw [e,v.map_mul];exact le_add_of_nonneg_left hk
  have ha' : Eqv v a' 0 := by rw [min_eq_left hle] at hmin;exact hmin
  have hlt : v a'<v (a-a') := by
    rw [show v a'=↑(0:ℝ) from ha',show v (a-a')=↑c from hgap,WithTop.coe_lt_coe]
    linarith
  have ha : Eqv v a 0 := by
    simpa [Eqv] using (v.map_add_eq_of_lt_right hlt).trans ha'
  have hu : Eqv v (a*a') 0 := by simpa using ha.mul ha'
  have hs : Eqv v ((a*b'-a'*b)/(a*a')) c := by simpa using hm.div hu
  refine ⟨_,⟨ha.ne,?_⟩,hs,?_⟩
  · rw [e]
    field_simp [ha.ne,ha'.ne]
  · intro E _ j
    obtain ⟨da,da',lm⟩ := hjet j
    have lu := (dmul da da' ha.ge ha'.ge le_rfl).log hu
    have ls := lm.div (lu.down (by norm_num)) hm.ne hu.ne (by norm_num)
    exact (ls.diff hs.ge).down (by linarith)

structure ContactData (f : Frame K x z) (v : Gauss.Val K) (ω : K) (c : ℝ) : Prop where
  root : Eqv v (f.U-ω) c
  wedge : Eqv v (det f.ζ f.U ω) c
  unit : lineMin v f.ζ ω=↑(0:ℝ)
  jet : ∀ {E : Type} [Field E] (j : Lift v E),
    (Diff j f.a 0 ∧ Diff j f.b 0) ∧
    (Diff j (1-ω) 0 ∧ Diff j (f.ζ-f.ζ^2*ω) 0) ∧
    Log j (det f.ζ f.U ω) (-1)

theorem contact_data (f : Frame K x z) (hv : At v q) (h3 : q≠3)
    (ha : a=1 ∨ a= -1) (hc : 1≤c) (h : Delta v f.U a c)
    (ht : Touch f v a c) : ∃ ω, ω^3=a ∧ ContactData f v ω c := by
  obtain ⟨ω,ho,hw,hm,_,hu⟩ := ht
  refine ⟨ω,ho,hw,hm,hu,?_⟩
  intro E _ j
  obtain ⟨ht',dt,hw',dw⟩ := delta_diff hv h3 j ha hc h ho
  exact ⟨line_diff hv h3 j f ht' dt,line_diff hv h3 j f hw' dw,
    det_log hv h3 j f ha hc h ho hw⟩

variable [CharZero K]

theorem x_ratio (f : Frame K x z) (hz : 0<z) (hc : 1≤c) (hd : d≤c-1)
    (h : ContactData f v ω c) (hk : Ge v k 0) (e : f.ζ-f.ζ^2*ω=k*(1-ω)) :
    ∃ s, XDir f k s ∧ Depth v s c d := by
  have ha : Eqv v (f.a-(1-ω)) c := by
    unfold Eqv
    rw [show f.a-(1-ω)= -(f.U-ω) by unfold Frame.a;ring,v.map_neg]
    exact h.root
  obtain ⟨s,⟨hn,hs⟩,ht⟩ :=
    ratio (b:=f.b) hc hd hk e h.unit ha h.wedge
      (fun j => ⟨(h.jet j).1.1,(h.jet j).2.1.1,(h.jet j).2.2⟩)
  refine ⟨s,⟨?_,?_⟩,ht⟩
  · rw [f.X_eq hz];exact mul_ne_zero (f.m_ne hz) hn
  · rw [f.X_eq hz,f.Y_eq hz]
    linear_combination f.m*hs

theorem y_ratio (f : Frame K x z) (hz : 0<z) (hc : 1≤c) (hd : d≤c-1)
    (h : ContactData f v ω c) (hk : Ge v k 0) (e : 1-ω=k*(f.ζ-f.ζ^2*ω)) :
    ∃ s, YDir f k s ∧ Depth v s c d := by
  have hz' : Eqv v f.ζ 0 := val_zeta v f.hz
  have hb : Eqv v (f.b-(f.ζ-f.ζ^2*ω)) c := by
    unfold Eqv
    rw [show f.b-(f.ζ-f.ζ^2*ω)= -(f.ζ^2*(f.U-ω)) by unfold Frame.b;ring,v.map_neg]
    simpa [Eqv] using (hz'.pow 2).mul h.root
  have hm : min (v (f.ζ-f.ζ^2*ω)) (v (1-ω))=↑(0:ℝ) := by rw [min_comm];exact h.unit
  have ed : f.b*(1-ω)-(f.ζ-f.ζ^2*ω)*f.a= -(det f.ζ f.U ω) := by
    unfold det Frame.a Frame.b;ring
  have hw : Eqv v (f.b*(1-ω)-(f.ζ-f.ζ^2*ω)*f.a) c := by
    unfold Eqv;rw [ed,v.map_neg];exact h.wedge
  have hj : ∀ {E : Type} [Field E] (j : Lift v E),
      Diff j f.b 0 ∧ Diff j (f.ζ-f.ζ^2*ω) 0 ∧ Log j (f.b*(1-ω)-(f.ζ-f.ζ^2*ω)*f.a) (-1) := by
    intro E _ j
    refine ⟨(h.jet j).1.2,(h.jet j).2.1.2,?_⟩
    rw [ed,←neg_one_mul]
    exact ((log_neg1 j).down (by norm_num)).mul (h.jet j).2.2 (neg_ne_zero.mpr one_ne_zero)
      h.wedge.ne (by norm_num)
  obtain ⟨s,⟨hn,hs⟩,ht⟩ := ratio hc hd hk e hm hb hw hj
  refine ⟨s,⟨?_,?_⟩,ht⟩
  · rw [f.Y_eq hz];exact mul_ne_zero (f.m_ne hz) hn
  · rw [f.X_eq hz,f.Y_eq hz]
    linear_combination f.m*hs

end Jets
end FC.Fibre.Gauss
#print axioms FC.Fibre.Gauss.Jets.x_ratio
#print axioms FC.Fibre.Gauss.Jets.y_ratio
