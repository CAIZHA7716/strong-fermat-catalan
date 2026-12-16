import PositiveGain

/-! For fixed marks, flags and reading order it suffices to specify
the dependence on the slot orders at rational shifts. This removes
a separate integrability premise for the joint pivot sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Positive
open Gain Real Set MeasureTheory intervalIntegral

abbrev Pattern := ℕ × ℕ × ℕ
def patterns : Finset Pattern :=
  (Finset.range 3).product ((Finset.range 3).product (Finset.range 3))
def pattern (P : Profile) (p u : ℝ) : Pattern :=
  (Zero.orderAt P u,Zero.orderAt P (p*u),Zero.orderAt P (p^2*u))
def region (P : Profile) (p : ℝ) (a : Pattern) := pattern P p ⁻¹' {a}

variable {P : Profile} {p u v w : ℝ}

theorem measurable_order (P : Profile) : Measurable (Zero.orderAt P) := by
  induction P with
  | nil =>
    have h : Zero.orderAt []=fun _ => 0 := by funext z; simp [Zero.orderAt]
    rw [h]
    exact measurable_const
  | cons I P ih =>
    let g := fun z : ℝ =>
      if (I.1:ℝ)≤z ∧ z<I.2.1 then (if I.2.2 then 2 else 1 : ℕ) else 0
    have he : Zero.orderAt (I::P)=g+Zero.orderAt P := by
      funext z
      simp only [Zero.orderAt,List.map_cons,List.sum_cons,Pi.add_apply,g]
    have hm : Measurable g :=
      Measurable.ite measurableSet_Ico measurable_const measurable_const
    rw [he]
    exact hm.add ih

theorem measurable_region (P : Profile) (p : ℝ) (a : Pattern) :
    MeasurableSet (region P p a) := by
  have hp (r : ℝ) : Measurable (fun u => Zero.orderAt P (r*u)) :=
    (measurable_order P).comp (measurable_const.mul measurable_id)
  exact (measurableSet_singleton a).preimage
    ((measurable_order P).prodMk ((hp p).prodMk (hp (p^2))))

theorem pattern_mem (hs : Sorted P) (p u : ℝ) : pattern P p u ∈ patterns := by
  unfold pattern patterns
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (layers_le_two hs _)),?_⟩
  apply Finset.mem_product.mpr
  exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (layers_le_two hs _)),
    Finset.mem_range.mpr (Nat.lt_succ_of_le (layers_le_two hs _))⟩

def Column.work (s : Column P p) (u x : ℝ) :=
  s.layers u 0 x + s.layers u 1 x/p + s.layers u 2 x/p^2

/-- Dependence on u at fixed rational shift x is only through the
three orders. The weighted sum may be invariant even if individual
pivots have been computed in different admissible orders. -/
def Column.uniform (s : Column P p) :=
  ∀ u∈Ico 1 p, ∀ v∈Ico 1 p, pattern P p u=pattern P p v →
    ∀ x : ℚ, 0≤x → s.work u x=s.work v x

variable {s : Column P p}

theorem Column.work_cont (s : Column P p) (hu : u∈Ico 1 p) :
    Continuous (s.work u) :=
  ((s.layers_cont hu (by decide : 0≤(2:ℕ))).add
    ((s.layers_cont hu (by decide : 1≤(2:ℕ))).div_const p)).add
    ((s.layers_cont hu (by decide : 2≤(2:ℕ))).div_const (p^2))

theorem Column.uniform.eq (h : s.uniform) (hu : u∈Ico 1 p) (hv : v∈Ico 1 p)
    (he : pattern P p u=pattern P p v) {x : ℝ} (hx : 0≤x) : s.work u x=s.work v x := by
  exact le_antisymm (extend hx (s.work_cont hu) (s.work_cont hv) fun t ht =>
      (h u hu v hv he t ht).le)
    (extend hx (s.work_cont hv) (s.work_cont hu) fun t ht =>
      (h v hv u hu he.symm t ht).le)

def Column.part (s : Column P p) (w : ℝ) (a : Pattern) :=
  (region P p a).indicator (fun u => s.value w u/u^2)

theorem Column.uniform.part (h : s.uniform) (hs : Supported P) (hp : 2≤p)
    (hw : 0≤w) (a : Pattern) : IntegrableOn (s.part w a) (Ioo 1 p) volume := by
  by_cases hex : ∃ v∈Ico 1 p, pattern P p v=a
  · obtain ⟨v,hv,hve⟩ := hex
    have hc : Continuous (fun u => s.work v (w*u)) :=
      (s.work_cont hv).comp (continuous_const.mul continuous_id)
    have h1 : 1≤p := by linarith
    have hi : IntegrableOn (fun u => s.work v (w*u)/u^2) (Ioo 1 p) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le h1).mp (weighted_int zero_lt_one h1 hc)
    apply (hi.indicator (measurable_region P p a)).congr_fun _ measurableSet_Ioo
    intro u hu
    have hu' : u∈Ico 1 p := ⟨hu.1.le,hu.2⟩
    by_cases he : u ∈ region P p a
    · have hvu : pattern P p v=pattern P p u := hve.trans (show pattern P p u=a from he).symm
      have hh := h.eq hv hu' hvu (mul_nonneg hw (zero_le_one.trans hu'.1))
      simp only [Column.part,indicator_of_mem he,hh,s.value_eq hs hp hu']
      rfl
    · simp only [Column.part,indicator_of_notMem he]
  · have hi : IntegrableOn (fun _ => (0:ℝ)) (Ioo 1 p) volume := integrable_zero _ _ _
    apply hi.congr_fun _ measurableSet_Ioo
    intro u hu
    have hn : u∉region P p a := fun he => hex ⟨u,⟨hu.1.le,hu.2⟩,he⟩
    exact (indicator_of_notMem hn _).symm

theorem Column.uniform.integrable (h : s.uniform) (hs : Supported P) (hp : 2≤p)
    (hw : 0≤w) : s.integrable w := by
  have he : (fun u => s.value w u/u^2)=fun u => ∑ a ∈ patterns, s.part w a u := by
    funext u
    rw [Finset.sum_eq_single_of_mem (pattern P p u) (pattern_mem hs.sorted p u)]
    · exact (indicator_of_mem (show u∈region P p (pattern P p u) from rfl)
        (fun v => s.value w v/v^2)).symm
    · intro a _ ha
      have hn : u∉region P p a := fun hu => ha (show pattern P p u=a from hu).symm
      exact indicator_of_notMem hn _
  rw [Column.integrable,he,intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : 1≤p)]
  exact integrable_finsetSum patterns (fun a _ => h.part hs hp hw a)

end FC.Positive
#print axioms FC.Positive.Column.uniform.integrable
