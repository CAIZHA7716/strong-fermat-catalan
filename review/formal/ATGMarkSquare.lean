import ATGMarkAllCosts

/-! The integrated sum of the squared row orders is computed on the actual frequency partition. This also handles the scalar-only cells. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet MeasureTheory Set FeeBridge

variable {q N n : ℕ} {P : Gain.Profile}

def moment (N n : ℕ) (P : Gain.Profile) (z : ℝ) :=
  ∑ i : Ix n,((n*Trace.t N z-(n/2)*Zero.orderAt P z+Zero.orderAt P z*i.val:ℕ):ℝ)^2

theorem moment_out (hs : FC.Positive.Supported P) (hN : 4≤N) (n : ℕ) (z : ℝ)
    (hz : z∉Ico (1:ℝ) ((N:ℝ)+1)) : moment N n P z=0 := by
  have ht : Trace.t N z=0 := by exact_mod_cast Grid.trace_out N z hz
  have h : (4:ℝ)≤N := by exact_mod_cast hN
  have hm := Positive.outside hs (show z<1 ∨ 5≤z by
    simp only [mem_Ico,not_and_or,not_le,not_lt] at hz
    rcases hz with h|h
    · exact .inl h
    exact .inr (by linarith))
  simp [moment,ht,hm]

theorem moment_support (hs : FC.Positive.Supported P) (hq : q.Prime)
    (hN : 4≤N) (n : ℕ) : SupportedAt q N (moment N n P) :=
  fun z hz => moment_out hs hN n z (fun h => hz ⟨h.1,h.2.trans_le (band_bound hq N)⟩)

variable (G : Grid P N)

theorem moment_step (n : ℕ) (i : Fin G.count) (z : ℝ) (hz : z∈G.cell i) :
    moment N n P z=moment N n P (G.left i) := by
  unfold moment
  rw [G.flatMark i z hz,G.flatTrace i z hz]

theorem moment_sum (hs : FC.Positive.Supported P) (hN : 4≤N) (n : ℕ) :
    G.symSquare n=G.e*∫ z in Ioi (0:ℝ), moment N n P z/z^2 := by
  have hh := G.account _ (moment_step G n) (moment_out hs hN n) 0 1
  simp only [zero_mul,zero_add,one_mul,one_div,inv_mul_eq_div] at hh
  rw [←hh,Grid.symSquare]
  simp only [Grid.square]
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum]
  rfl

include G in
theorem moment_integrable (hs : FC.Positive.Supported P) (hN : 4≤N) (n : ℕ) :
    IntegrableOn (fun z => moment N n P z/z^2) (Ioi (0:ℝ)) MeasureTheory.volume := by
  classical
  let f := moment N n P
  have he (z : ℝ) : (∑ i,G.atom f 0 1 i z) = G.e*(f z/z^2) := by
    have hh (i : Fin G.count) :
        G.atom f 0 1 i z = if z∈G.cell i then f z/z^2 else 0 := by
      unfold Grid.atom
      by_cases h : z∈G.cell i
      · rw [indicator_of_mem h,ite_eq_left h,show f z=f (G.left i) from moment_step G _ _ _ h]
        ring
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
    simp [f,moment_out hs hN n z hz]
  have hi := integrable_finsetSum Finset.univ (fun i _ => (G.atom_eval f 0 1 i).1)
  have hp : (G.e:ℝ)≠0 := by exact_mod_cast G.positive.ne'
  apply (hi.div_const (G.e:ℝ)).congr
  exact Filter.Eventually.of_forall fun z => by
    change (∑ i,G.atom f 0 1 i z)/G.e=f z/z^2
    rw [he,mul_div_cancel_left₀ _ hp]

theorem moment_eval (hs : FC.Positive.Supported P) (hq : q.Prime)
    (hN : 4≤N) (n : ℕ) :
    Evaluates (μq q) (fun u => band q (N+1) (moment N n P) u/u^2)
      (G.symSquare n/G.e) := by
  have hp : (G.e:ℝ)≠0 := by exact_mod_cast G.positive.ne'
  rw [moment_sum G hs hN,mul_div_cancel_left₀ _ hp]
  exact band_eval (prime hq) (moment_support hs hq hN n) (moment_integrable G hs hN n)

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.moment_eval
