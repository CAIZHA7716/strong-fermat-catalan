import ATGMarkSixBox

/-! The primitive of the two real-side kernels. Mixed differences handle both self-pairs and adjacent cells, including their common endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Box

def ks (a b : ℝ) := -G*min a b/2+(ff |a-b|+2*ff (min a b))/4
def kr (a b : ℝ) := ff (a+b)/4
def ker (a b : ℝ) := ks a b - kr a b
def rect (K : ℝ → ℝ → ℝ) (I J : Interval) :=
  I.2.2 * J.2.2 * (K I.2.1 J.2.1 - K I.1 J.2.1 - K I.2.1 J.1 + K I.1 J.1)

variable {I J : Interval} {L : List Interval}

theorem rect_swap (I J : Interval) : rect ks I J = rect ks J I := by
  have hc (a b : ℝ) : ks a b=ks b a := by rw [ks,ks,min_comm,abs_sub_comm]
  unfold rect
  rw [hc I.2.1 J.2.1,hc I.1 J.2.1,hc I.2.1 J.1,hc I.1 J.1]
  ring

theorem diag_ks (h : Ordered I) : diag I=rect ks I I := by
  obtain ⟨a,b,k⟩ := I
  have ha : 0<a := h.left
  have hb : 0<b := h.right
  have hab : a<b := h.2
  have hw : FeeBridge.width (a,b,k) = b-a := by
    simpa only [FeeBridge.width,intervalIntegral.integral_const,smul_eq_mul,mul_one]
      using reciprocal ha hb (fun _ => 1)
  have ht : T (a,b,k)=b/a := by simp only [T,div_eq_mul_inv,inv_inv];ring
  have hs := shape ha hab
  have hf : ff 0=0 := by simp [ff]
  simp only [diag,hw,ht,rect,ks,min_self,min_eq_left hab.le,min_eq_right hab.le,
    sub_self,abs_zero,hf,abs_of_nonpos (sub_nonpos.mpr hab.le),neg_sub,
    abs_of_nonneg (sub_nonneg.mpr hab.le)]
  linear_combination k^2/2*hs

theorem same_ks (h : Ordered I) (hj : Ordered J) (he : I.2.1≤J.1) :
    FeeBridge.same I J = rect ks I J + rect ks J I := by
  rw [rect_swap J I,FeeBridge.same,(Box.product_eval (s:=true) h hj (fun _ => he)).2,
    Hcommon h.left h.2.le he hj.2.le]
  have h1 := h.2.le.trans he
  have h2 := he.trans hj.2.le
  have h3 := h1.trans hj.2.le
  simp only [rect,ks,min_eq_left he,min_eq_left h1,min_eq_left h2,min_eq_left h3,
    abs_of_nonpos (sub_nonpos.mpr he),abs_of_nonpos (sub_nonpos.mpr h1),
    abs_of_nonpos (sub_nonpos.mpr h2),abs_of_nonpos (sub_nonpos.mpr h3),neg_sub]
  ring

theorem upper_kr (h : ∀ I ∈ L, Ordered I) :
    upper L = allpairs L (rect kr) := by
  rw [upper,(Box.whole_eval h).2,div_eq_mul_inv,← allpairs_mul]
  apply allpairs_congr
  intro I hi J hj
  have h₁ := h I hi
  have h₂ := h J hj
  rw [Hreflected h₁.left h₁.2.le h₂.left h₂.right]
  unfold rect kr
  ring

theorem cp_ks (h : ∀ I ∈ L, Ordered I) (hs : Sorted L) :
    CP L = allpairs L (rect ks) := by
  induction L with
  | nil => simp [CP,sameCross,allpairs]
  | cons I L ih =>
    obtain ⟨hI,hL⟩ := List.forall_mem_cons.mp h
    obtain ⟨he,hs'⟩ := List.pairwise_cons.mp hs
    have hu : L.map (FeeBridge.same I)=L.map (fun J => rect ks I J + rect ks J I) :=
      List.map_congr_left fun J hj => same_ks hI (hL J hj) (he J hj)
    rw [allpairs_cons,← ih hL hs',CP,List.map_cons,List.sum_cons,sameCross,hu,
      List.sum_map_add,diag_ks hI,CP]
    ring

theorem arch_eval (h : ∀ I ∈ L, Ordered I) (hs : Sorted L) :
    CP L - upper L = allpairs L (rect ker) := by
  rw [cp_ks h hs,upper_kr h]
  apply sub_eq_iff_eq_add.mpr
  rw [← allpairs_add]
  apply allpairs_congr
  intro I _ J _
  unfold rect ker
  ring

theorem cell_prop (N : ℕ) :
    (∀ I∈Trace.pieces N,Ordered I ∧ ((N:ℝ)+1)⁻¹≤I.1) ∧ Sorted (Trace.pieces N) := by
  induction N with
  | zero => simp [Trace.pieces,Sorted]
  | succ N ih =>
    have hN : 0<(N:ℝ)+1 := by positivity
    have hle : ((N:ℝ)+1+1)⁻¹<((N:ℝ)+1)⁻¹ := inv_strictAnti₀ hN (by linarith)
    rw [Trace.pieces,List.forall_mem_cons,Sorted,List.pairwise_cons]
    simp only [Trace.cell,Nat.cast_add,Nat.cast_one]
    exact ⟨⟨⟨⟨by positivity,hle⟩,le_rfl⟩,fun I hi => ⟨(ih.1 I hi).1,
      hle.le.trans (ih.1 I hi).2⟩⟩, fun I hi => (ih.1 I hi).2, ih.2⟩

theorem A_eval (N : ℕ) : Trace.A N = allpairs (Trace.pieces N) (rect ker) :=
  arch_eval (fun I hi => ((cell_prop N).1 I hi).1) (cell_prop N).2

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.A_eval
