import ATGMarkRaw

/-! The reciprocal-frequency average of the ordinary block has the required gain and projective scale. All functions are integrable on [1,q). -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Local FC.Positive FeeBridge MeasureTheory Set

variable {A C E : Type} [CommRing A] [CommRing C] [Field E] {v : Val E}
    {q N n : ℕ} {p : Period A q v} {P : Gain.Profile} {z w : ℝ}

def μq (q : ℕ) := MeasureTheory.volume.restrict (Ico (1:ℝ) q)

section Evaluates
variable {μ : Measure ℝ} {F G : ℝ → ℝ} {f g : ℝ}
theorem scale_eval (a : ℝ) (h : Evaluates μ F f) : Evaluates μ (fun x => a*F x) (a*f) :=
  ⟨h.1.const_mul a,by rw [integral_const_mul,h.2]⟩

theorem add_eval (h : Evaluates μ F f) (k : Evaluates μ G g) :
    Evaluates μ (fun x => F x+G x) (f+g) :=
  ⟨h.1.add k.1,by rw [integral_add h.1 k.1,h.2,k.2]⟩

theorem eval_congr (h : Evaluates (μq q) F f) (he : ∀ z∈Ico (1:ℝ) q,G z=F z) (hg : g=f) :
    Evaluates (μq q) G g := by
  have eq : G=ᵐ[μq q] F := ae_restrict_of_forall_mem measurableSet_Ico he
  exact ⟨h.1.congr eq.symm,(integral_congr_ae eq).trans (h.2.trans hg.symm)⟩
end Evaluates

theorem markBand_eval (hs : Supported P) (hq : q.Prime) (hN : 4≤N) :
    Evaluates (μq q) (fun z => markBand P q N z/z^2) (R (rev P)) := by
  have hi := (R_eval (H.supported hs).good).1
  simp_rw [order_eq] at hi
  rw [R]
  simp_rw [order_eq]
  exact band_eval (prime hq) (mark_support hs hq hN) hi

theorem layer_eval (hs : Supported P) (hq : q.Prime) (hw : 0≤w) (t : Template q) :
    Evaluates (μq q) (fun z => lg q*((t.column P).work z (z*w/lg q))/z^2) (D₀ P t w) := by
  have hq' : 0<lg q := Real.log_pos (prime hq)
  let u := w/lg q
  have hx : u*lg q=w := div_mul_cancel₀ w hq'.ne'
  have hi : Integrable (fun z => (t.column P).value u z/z^2) (μq q) := by
    rw [μq,←show MeasureTheory.volume.restrict (Ioc (1:ℝ) q)=
          MeasureTheory.volume.restrict (Ico (1:ℝ) q) from
         Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (prime hq).le).mp
      (t.integrable hs hq (div_nonneg hw hq'.le))
  have hh : Evaluates (μq q) (fun z => layers P t w z/z^2) (D₀ P t w) := by
    refine ⟨?_,rfl⟩
    rw [←hx]
    simp_rw [layers_eq P t hq,mul_div_assoc]
    exact hi.const_mul _
  apply eval_congr hh _ rfl
  intro z hz
  conv_rhs => rw [←hx,layers_eq P t hq,(t.column P).value_eq hs
    (by exact_mod_cast hq.two_le : (2:ℝ)≤q) hz]
  rw [show z*w/lg q=u*z by unfold u;ring]
  rfl

def block (q N n : ℕ) (P : Gain.Profile) (t : Template q) (c w : ℝ) :=
  Sym.J n*(gain P t w+c*lg q*R (rev P))+Sym.rank n*n^2*oneCharge (Trace.pieces N) q

theorem ordinary_eval (hs : Supported P) (hq : q.Prime) (hw : 0≤w)
    (hN : 4≤N) (n : ℕ) (t : Template q) (c : ℝ) :
    Evaluates (μq q) (fun z => ordinary hq N n (t.column P) c z (z*w/lg q)/z^2)
      (block q N n P t c w) := by
  have h₁ := add_eval (layer_eval hs hq hw t) (scale_eval (c*lg q) (markBand_eval hs hq hN))
  have h₂ := add_eval h₁ (scale_eval (-1/2) (mark_eval hs hq hN))
  have h₃ := add_eval (scale_eval (Sym.J n) h₂)
    (scale_eval (Sym.rank n*n^2) (trace_eval hq N))
  apply eval_congr h₃
  · intro z _
    unfold ordinary contactTerm orbit castOrd
    ring
  unfold block gain
  ring

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.ordinary_eval
