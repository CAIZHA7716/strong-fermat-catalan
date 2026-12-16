import FeeBridgeScalar

/-! Finite interval partitions, with multiplicities. Integration can be
passed through the whole grid once every rectangular piece is known
to be integrable. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.FeeBridge
open Real MeasureTheory Set intervalIntegral Fees

def Good (L : List Interval) := ∀ I ∈ L, Proper I
def Sorted (L : List Interval) := L.Pairwise (fun I J => I.2.1≤J.1)
def allpairs (L : List Interval) (f : Interval → Interval → ℝ) :=
  (L.map fun I => (L.map (f I)).sum).sum

variable {I J : Interval} {L : List Interval} {f g : Interval → Interval → ℝ}

theorem allpairs_congr (h : ∀ I ∈ L, ∀ J ∈ L, f I J=g I J) :
    allpairs L f=allpairs L g := by
  unfold allpairs
  apply congrArg List.sum
  exact List.map_congr_left fun I hi => congrArg List.sum (List.map_congr_left (h I hi))

theorem allpairs_add (L : List Interval) (f g : Interval → Interval → ℝ) :
    allpairs L (fun I J => f I J+g I J)=allpairs L f + allpairs L g := by
  simp only [allpairs,List.sum_map_add]

theorem allpairs_mul (L : List Interval) (f : Interval → Interval → ℝ) (r : ℝ) :
    allpairs L (fun I J => f I J*r)=allpairs L f * r := by
  simp only [allpairs,List.sum_map_mul_right]

theorem allpairs_zero (h : ∀ I ∈ L, ∀ J ∈ L, f I J=0) :
    allpairs L f=0 := by
  rw [allpairs_congr (g:=fun _ _ => 0) h]
  simp only [allpairs,List.sum_map_zero]

theorem allpairs_cons (I : Interval) (L : List Interval) (f : Interval → Interval → ℝ) :
    allpairs (I::L) f =
      f I I+(L.map (f I)).sum+(L.map fun J => f J I).sum+allpairs L f := by
  simp only [allpairs,List.map_cons,List.sum_cons,List.sum_map_add]
  ring

section
variable {α : Type} [MeasurableSpace α] {μ : Measure α}

def Evaluates (μ : Measure α) (F : α → ℝ) (r : ℝ) :=
  Integrable F μ ∧ (∫ x, F x ∂μ) = r

theorem list_integral (F : Interval → α → ℝ) (A : Interval → ℝ)
    (h : ∀ I ∈ L, Evaluates μ (F I) (A I)) :
    Evaluates μ (fun x => (L.map fun I => F I x).sum) (L.map A).sum := by
  induction L with
  | nil => simp [Evaluates]
  | cons I L ih =>
    have h₀ := h I List.mem_cons_self
    have h₁ := ih fun J hj => h J (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons,List.sum_cons]
    exact ⟨h₀.1.add h₁.1, (integral_add h₀.1 h₁.1).trans (congrArg₂ (·+·) h₀.2 h₁.2)⟩

theorem pair_integral (F : Interval → Interval → α → ℝ) (A : Interval → Interval → ℝ)
    (h : ∀ I ∈ L, ∀ J ∈ L, Evaluates μ (F I J) (A I J)) :
    Evaluates μ (fun x => allpairs L (fun I J => F I J x)) (allpairs L A) := by
  exact list_integral (fun I x => (L.map fun J => F I J x).sum)
    (fun I => (L.map (A I)).sum) (fun I hi => list_integral (F I) (A I) (h I hi))

end

def oneAt (I : Interval) (z : ℝ) := (window I).indicator (fun _=>I.2.2) z
def orderAt (L : List Interval) (z : ℝ) := (L.map fun I => oneAt I z).sum

theorem order_mul (L : List Interval) (u v r : ℝ) :
    orderAt L u * orderAt L v * r =
      allpairs L (fun I J => oneAt I u * oneAt J v * r) := by
  simp only [orderAt,allpairs,List.sum_map_mul_right,List.sum_map_mul_left]

variable {q : ℝ}
def pairScalar (I J : Interval) (q z : ℝ) := oneAt I z * oneAt J (z/q) / z^2
def Hcontact (L : List Interval) (q : ℝ) :=
  ∫ z in Ioi (0:ℝ), orderAt L z * orderAt L (z/q) / z^2

theorem pairScalar_eval (h : Proper I) (hj : Proper J) (hq : 0<q) :
    Evaluates (volume.restrict (Ioi (0:ℝ))) (pairScalar I J q) (scalar I J q) := by
  have he : pairScalar I J q=(overlap I J q).indicator (fun z => I.2.2*J.2.2/z^2) := by
    funext z
    by_cases hu : z ∈ window I <;> by_cases hv : z/q ∈ window J <;>
      simp [pairScalar,oneAt,indicator,overlap,hu,hv]
  have hm : MeasurableSet (overlap I J q) := by
    rw [overlap_eq h hj hq]
    exact measurableSet_Ico
  have hint : IntegrableOn (fun z => I.2.2*J.2.2/z^2) (overlap I J q) volume := by
    rw [overlap_eq h hj hq]
    exact cut_integrable (inv_pos.mpr (lt_min h.right (div_pos hj.right hq))) _ _
  have hs : overlap I J q ⊆ Ioi (0:ℝ) := fun z hz =>
    (inv_pos.mpr h.right).trans_le hz.1.1
  rw [he]
  refine ⟨(hint.integrable_indicator hm).integrableOn, ?_⟩
  rw [setIntegral_indicator hm,inter_eq_self_of_subset_right hs]
  rfl

theorem contact_eval (h : Good L) (hq : 0<q) :
    Hcontact L q = allpairs L (fun I J => scalar I J q) := by
  have h1 := pair_integral (fun I J => pairScalar I J q) (fun I J => scalar I J q)
    (L:=L) (fun I hi J hj => pairScalar_eval (h I hi) (h J hj) hq)
  have h2 := h1.2
  simpa only [Hcontact,pairScalar,div_eq_mul_inv,← order_mul] using h2

theorem contact_eq (h : Good L) (hq : 0<q) :
    Hcontact L q = allpairs L (fun I J => Fees.finite I J q) := by
  rw [contact_eval h hq]
  exact allpairs_congr fun I hi J hj => scalar_eq (h I hi) (h J hj) hq

def charges (L : List Interval) := primeSum (fun n => Hcontact L n)

theorem charges_eq (h : Good L) :
    charges L = (allpairs L (fun I J => Fees.finite I J 2)+
      allpairs L (fun I J => Fees.finite I J 4))*log 2 +
      allpairs L (fun I J => Fees.finite I J 3)*log 3 := by
  have hz (n : ℕ) (hn : 5≤n) : Hcontact L n=0 := by
    have hh : (5:ℝ)≤n := by exact_mod_cast hn
    rw [contact_eval h (by linarith : (0:ℝ)<n)]
    exact allpairs_zero fun I hi J hj => scalar_vanish (h I hi) (h J hj) hh
  unfold charges
  rw [prime_truncate _ hz]
  norm_num [contact_eq h]

end FC.FeeBridge
#print axioms FC.FeeBridge.charges_eq
