import ATGMarkTransfer
import Mathlib.Data.Nat.Prime.Infinite

/-! The quantifier order in H is important: first the truncated
trace, then an auxiliary prime, then an even degree. The weaker
existential version is already enough for the final comparison.
Neither version below is asserted without external input. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.ATG
open H Jet FeeBridge
variable {K : Type} [Field K] [NumberField K] {T : Atlas K}

def Stages (T : Atlas K) :=
  ∀ P, Positive.Supported P → ∀ (g : Metric) (X Y : K), X≠0 ∨ Y≠0 →
    ∀ d : H.Data X Y, d.Stable P → ∀ N,4≤N → ∀ ε : ℝ,0<ε →
      ∃ n : ℕ,0<n ∧ Even n ∧ ∃ (G : Grid P N) (F : Packet G n),
        Nonempty (F.Comparison T g d) ∧ F.error (arch g X Y) ≤ ε*G.e*Sym.J n

/-- Numerical projection of H's eventual statement. The initial
totally imaginary field has degree e₀. The lower cutoff on M can
absorb all primes ramifying there. -/
def EventualStages (T : Atlas K) :=
  ∀ P, Positive.Supported P → ∀ (g : Metric) (X Y : K), X≠0 ∨ Y≠0 →
    ∀ d : H.Data X Y, d.Stable P → ∀ N,4≤N → ∀ ε : ℝ,0<ε →
      ∃ e₀ : ℕ, 0<e₀ ∧ ∃ M₀ : ℕ, ∀ M≥M₀, Nat.Prime M → 2<M →
        ∃ n₀ : ℕ, ∀ n≥n₀, 0<n → Even n → ∃ (G : Grid P N) (F : Packet G n),
          G.e=e₀*(M-1) ∧ Nonempty (F.Comparison T g d) ∧
            F.error (arch g X Y) ≤ ε*G.e*Sym.J n

theorem EventualStages.stages (h : EventualStages T) : Stages T := by
  intro P hs g X Y hx d hd N hN ε hε
  obtain ⟨_,_,M₀,hM⟩ := h P hs g X Y hx d hd N hN ε hε
  obtain ⟨M,hm,hp⟩ := Nat.exists_infinite_primes (M₀+3)
  obtain ⟨n₀,hn⟩ := hM M (by omega) hp (by omega)
  let n := (n₀+1)+(n₀+1)
  have hne : Even n := ⟨_,rfl⟩
  have hn₀ : n₀≤n := by unfold n;omega
  have hnp : 0<n := by unfold n;omega
  obtain ⟨G,F,_,hc,hf⟩ := hn n hn₀ hnp hne
  exact ⟨n,hnp,hne,G,F,hc,hf⟩

theorem Stages.from_small (h : Stages T) (ha : Local.Presented T) (ht : H.Trace.Small) :
    StableMark T := by
  intro P hs g X Y hx d hd
  apply le_of_forall_pos_le_add
  intro ε hε
  have he := half_pos hε
  obtain ⟨N,hN,hw⟩ := ht _ he
  obtain ⟨n,hp,hn,G,F,⟨c⟩,hf⟩ := h P hs g X Y hx d hd N hN (ε/2) he
  have hj := Sym.J_pos hp
  have hu : 0<(G.e:ℝ) := by exact_mod_cast G.positive
  have ht : Sym.rank n*n^2/Sym.J n*Trace.W N ≤ ε/2 := by
    have h₀ : 0≤Sym.rank n*n^2/Sym.J n := by unfold Sym.rank;positivity
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (Trace.W N)) h₀
    have h₂ := mul_le_mul_of_nonneg_right (Sym.scale hp).2.le (abs_nonneg (Trace.W N))
    linarith only [h₁,h₂,hw]
  have hm : F.error (arch g X Y)/(G.e*Sym.J n) ≤ ε/2 := by
    apply (div_le_iff₀ (mul_pos hu hj)).mpr
    rw [←mul_assoc]
    exact hf
  linarith only [ht,hm,c.transfer ha hs hx hN hn hp]

theorem Stages.stable (h : Stages T) (ha : Local.Presented T) (ht : H.Trace.NullEstimate) :
    StableMark T := h.from_small ha (fun _ he => ht.small he)

theorem Stages.canonical [IsGalois ℚ K] (h : Stages (Local.Cp.atlas K))
    (ht : H.Trace.NullEstimate) : SingleMark (Local.Cp.atlas K) :=
  (h.stable (Local.Cp.presented K) ht).canonical

end FC.Fibre.ATG
#print axioms FC.Fibre.ATG.EventualStages.stages
#print axioms FC.Fibre.ATG.Stages.stable
#print axioms FC.Fibre.ATG.Stages.canonical
