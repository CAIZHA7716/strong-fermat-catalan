import ATGMarkTrace

/-! Bookkeeping for a common finite frequency partition. The grid
may include extra scalar-only intervals. On the core it is required
to cover precisely e copies, one for each automorphism. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.ATG.H
open Jet Real FeeBridge Set MeasureTheory
open scoped Classical

structure Grid (P : Gain.Profile) (N : ℕ) where
  e : ℕ
  positive : 0<e
  count : ℕ
  left : Fin count → ℝ
  right : Fin count → ℝ
  pos : ∀ i, 0<left i
  lt : ∀ i, left i<right i
  cover : ∀ z∈Ico (1:ℝ) ((N:ℝ)+1),
    (Finset.univ.filter (fun i => z∈Ico (left i) (right i))).card=e
  flatMark : ∀ i, ∀ z∈Ico (left i) (right i), Zero.orderAt P z=Zero.orderAt P (left i)
  flatTrace : ∀ i, ∀ z∈Ico (left i) (right i), Trace.t N z=Trace.t N (left i)

namespace Grid
variable {P : Gain.Profile} {N : ℕ} (G : Grid P N)

def cell (i : Fin G.count) := Ico (G.left i) (G.right i)
def r (i : Fin G.count) := 1/G.left i-1/G.right i
def b (i : Fin G.count) := log (G.right i)-log (G.left i)

def atom (f : ℝ → ℝ) (w u : ℝ) (i : Fin G.count) :=
  (G.cell i).indicator (fun z => (w*z+u)/z^2*f (G.left i))

theorem atom_eval (f : ℝ → ℝ) (w u : ℝ) (i : Fin G.count) :
    Evaluates (volume.restrict (Ioi (0:ℝ))) (G.atom f w u i)
      ((w*G.b i + u*G.r i)*f (G.left i)) := by
  have h := (G.lt i).le
  have hi : IntegrableOn (fun z => (w*z+u)/z^2*f (G.left i)) (G.cell i) volume := by
    have hc : ContinuousOn (fun z : ℝ => (w*z+u)/z^2*f (G.left i))
        (Icc (G.left i) (G.right i)) := by
      have hc : ContinuousOn (fun z : ℝ => w*z+u) (Icc (G.left i) (G.right i)) :=
        (continuousOn_const.mul continuousOn_id).add continuousOn_const
      exact (hc.div (continuousOn_id.pow 2)
        (fun z hz => pow_ne_zero 2 ((G.pos i).trans_le hz.1).ne')).mul continuousOn_const
    exact hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hs : G.cell i⊆Ioi (0:ℝ) := fun z hz => (G.pos i).trans_le hz.1
  refine ⟨(hi.integrable_indicator measurableSet_Ico).integrableOn,?_⟩
  rw [atom,setIntegral_indicator (show MeasurableSet (G.cell i) from measurableSet_Ico),
    inter_eq_self_of_subset_right hs,cell,integral_mul_const,integral_Ico_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le h,Gain.int_affine (G.pos i) h]
  rfl

theorem account (f : ℝ → ℝ) (hf : ∀ i, ∀ z∈G.cell i, f z=f (G.left i))
    (ho : ∀ z∉Ico (1:ℝ) ((N:ℝ)+1),f z=0) (w u : ℝ) :
    (∑ i,(w*G.b i+u*G.r i)*f (G.left i)) =
      G.e * ∫ z in Ioi (0:ℝ), (w*z+u)/z^2*f z := by
  have he (z : ℝ) : (∑ i,G.atom f w u i z) = G.e*((w*z+u)/z^2*f z) := by
    have hh (i : Fin G.count) :
        G.atom f w u i z = if z∈G.cell i then (w*z+u)/z^2*f z else 0 := by
      unfold atom
      by_cases h : z∈G.cell i
      · rw [indicator_of_mem h,ite_eq_left h,hf i z h]
      rw [indicator_of_notMem h,ite_eq_right h]
    simp_rw [hh]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    by_cases hz : z∈Ico (1:ℝ) ((N:ℝ)+1)
    · have hh : (Finset.univ.filter (fun i => z∈G.cell i)).card=G.e := by
        rw [←G.cover z hz]
        apply congrArg Finset.card
        apply Finset.filter_congr
        intro i _
        exact Iff.rfl
      rw [hh]
    simp [ho z hz]
  rw [←integral_const_mul]
  simp_rw [←he]
  rw [integral_finsetSum _ (fun i _ => (G.atom_eval f w u i).1)]
  exact Finset.sum_congr rfl fun i _ => (G.atom_eval f w u i).2.symm

def a (i : Fin G.count) := Zero.orderAt P (G.left i)
def t (i : Fin G.count) := Trace.t N (G.left i)

theorem r_mark (hs : Positive.Supported P) (hN : 4≤N) :
    (∑ i,G.r i*G.a i)=G.e * R (rev P) := by
  have ho (z : ℝ) (hz : z∉Ico (1:ℝ) ((N:ℝ)+1)) : (Zero.orderAt P z:ℝ)=0 := by
    have hp : (4:ℝ)≤N := by exact_mod_cast hN
    rw [Positive.outside hs (show z<1 ∨ 5≤z by
      simp only [mem_Ico,not_and_or,not_le,not_lt] at hz;rcases hz with h|h
      · exact .inl h
      exact .inr (by linarith)),Nat.cast_zero]
  have he := G.account (fun z => (Zero.orderAt P z:ℝ))
    (fun i z h => congrArg Nat.cast (G.flatMark i z h)) ho 0 1
  simp only [zero_mul,one_mul,zero_add,one_div,inv_mul_eq_div] at he
  simpa only [R,order_eq,a] using he

theorem trace_out (N : ℕ) (z : ℝ) (hz : z∉Ico (1:ℝ) ((N:ℝ)+1)) :
    (Trace.t N z:ℝ)=0 := by
  simp only [mem_Ico,not_and_or,not_le,not_lt] at hz
  rcases hz with h|h
  · have h₀ : ⌊z⌋₊=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
      ((Nat.floor_lt' (by decide : (0:ℕ)+1≠0)).mpr (by simpa using h)))
    simp [Trace.t,h₀,Trace.digits]
  have ht := Trace.carries N z
  rw [ite_eq_right (not_lt.mpr h)] at ht
  exact_mod_cast ht

theorem r_trace : (∑ i,G.r i*G.t i)=G.e * R (Trace.pieces N) := by
  have he := G.account (fun z => (Trace.t N z:ℝ))
    (fun i z h => congrArg Nat.cast (G.flatTrace i z h)) (trace_out N) 0 1
  simp only [zero_mul,one_mul,zero_add,one_div,inv_mul_eq_div] at he
  simpa only [R,Trace.at_pieces,t] using he

theorem b_trace : (∑ i,G.b i*G.t i)=G.e * Trace.B N := by
  have he := G.account (fun z => (Trace.t N z:ℝ))
    (fun i z h => congrArg Nat.cast (G.flatTrace i z h)) (trace_out N) 1 0
  simp only [one_mul,zero_mul,add_zero,t] at he ⊢
  rw [he,Trace.B]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
  have h : 0<z := hz
  field_simp

end Grid
end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.Grid.r_mark
#print axioms FC.Fibre.ATG.H.Grid.r_trace
#print axioms FC.Fibre.ATG.H.Grid.b_trace
