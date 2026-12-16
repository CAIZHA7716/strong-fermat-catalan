import DJetTests
import DJetArch
import FeeBridgeTail

/-! A single nonrational mark suffices on D. Its local lower bound
holds before averaging and its archimedean height is the same at each
embedding. A constant family transports this stronger result to the
existing six-mark interface. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Fibre.D
open Jet Gain Six

structure System (K : Type) [Field K] (A B C : ℕ) where
  r : D.Root K B C
  p : Places B C
  extra : A.primeFactors ⊆ p.S
  v : ℕ → ℕ → Val K
  atPrime : ∀ q, Nat.Prime q → ∀ t∈p.above q, Normal (v q t) q
  positive : ∀ q, Nat.Prime q → ∀ t∈p.above q, 0≤p.weight q t
  embeddings : Finset ℕ
  emb : ℕ → K →+* ℂ
  weight : ℕ → ℝ
  nonneg : ∀ t∈embeddings, 0≤weight t
  mass : ∑ t∈embeddings, weight t=1
  raw : ℕ → ℕ → ℝ

variable {K : Type} [Field K] {A B C q : ℕ}

theorem root_exists (B C : ℕ) : Nonempty (D.Root ℂ B C) := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3:ℂ) (by decide : 0<2)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (B:ℂ) (by decide : 0<2)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (C:ℂ) (by decide : 0<2)
  obtain ⟨L,hL⟩ := IsAlgClosed.exists_pow_nat_eq (c+b) (by decide : 0<3)
  obtain ⟨R,hR⟩ := IsAlgClosed.exists_pow_nat_eq (c-b) (by decide : 0<3)
  exact ⟨⟨(s-1)/2,b,c,L,R,by linear_combination (1/4)*hs,hb,hc,hL,hR⟩⟩

namespace System
variable (s : System K A B C)

def gain := FeeBridge.perUnit d5 s.raw
def adjust (q t : ℕ) := s.r.row (s.v q t)
def height := (∑ k∈s.embeddings, s.weight k*s.r.infinity (s.emb k))-total s.p s.adjust

def localData : Prop := ∀ q, Nat.Prime q → ∀ t∈s.p.above q,
  s.r.Sample (s.v q t) q (s.gain q t)

def nonrational : Prop := ∀ φ : K →+* ℂ, ¬Mark.RationalPoint (φ s.r.z) (φ s.r.U)

def spectral : Prop := s.nonrational → FeeBridge.AllPrimes s.p d5 s.raw s.height

theorem actual (h : D.Input A B C) (hq : q.Prime) (t : ℕ) (ht : t∈s.p.above q) :
    min (s.v q t s.r.rowX) (s.v q t s.r.rowY)=↑(s.adjust q t) :=
  s.r.actual h (s.atPrime q hq t ht)

theorem arch (h : D.Input A B C) :
    s.height+total s.p s.adjust=outer6 B C := by
  rw [height,sub_add_cancel]
  simp_rw [s.r.infinity_eq h]
  rw [←Finset.sum_mul,s.mass,one_mul]

theorem outside (h : D.Input A B C) (hq : q.Prime) (ho : q∉s.p.S) :
    m q A=0 ∧ m q B=0 ∧ m q C=0 ∧ q≠2 ∧ q≠3 := by
  refine ⟨?_,?_,?_,fun he => ho (he.symm ▸ s.p.two),fun he => ho (he.symm ▸ s.p.three)⟩
  · by_contra hh
    exact ho (s.extra (Nat.mem_primeFactors.mpr ⟨hq,m_dvd hh,h.hp.1.ne'⟩))
  · by_contra hh
    exact ho (s.p.left (Nat.mem_primeFactors.mpr ⟨hq,m_dvd hh,h.hp.2.1.ne'⟩))
  · by_contra hh
    exact ho (s.p.right (Nat.mem_primeFactors.mpr ⟨hq,m_dvd hh,h.hp.2.2.1.ne'⟩))

variable [CharZero K]

theorem tail (h : D.Input A B C) (hs : s.localData) : FeeBridge.Outside s.p s.raw := by
  apply FeeBridge.outside_of_local
  intro q hq ho t ht
  refine ⟨s.positive q hq t ht,?_⟩
  obtain ⟨ha,hb,hc,h₂,h₃⟩ := s.outside h hq ho
  have hv := s.atPrime q hq t ht
  have hh := s.r.bound h hv hq (hs q hq t ht)
  have hg : 0≤s.gain q t := by
    simpa [lowerD,FC.Uniform.rateD,m_eq hb,m_eq hc,h₂,h₃,s.r.outside h hv h₃ ha] using hh
  have hl : 0<lg q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hm : 0<(Gain.mass d5:ℝ) := Positive.supported_d5.mass_pos
  change 0≤s.raw q t/((Gain.mass d5:ℝ)*lg q) at hg
  simpa only [zero_mul] using (le_div_iff₀ (mul_pos hm hl)).mp hg

theorem compare (h : D.Input A B C) (hall : Refined.All6) (hs : s.localData)
    (hr : s.spectral) : total s.p s.gain ≤ s.height + Fees.fee Fees.D :=
  FeeBridge.compare_all FeeBridge.match_d5 (hr (s.r.irrational h hall)) (s.tail h hs)

def family (h : D.Input A B C) (hall : Refined.All6) (hs : s.localData) (hr : s.spectral) :
    Family B C (Fin 6) (outer6 B C) (Fees.fee Fees.D) where
  toPlaces := s.p
  gain := fun _ => s.gain
  adjust := fun _ => s.adjust
  height := fun _ => s.height
  compare _ := s.compare h hall hs hr
  heights := by
    rw [←Finset.sum_add_distrib]
    simp [s.arch h]

theorem given (h : D.Input A B C) (hall : Refined.All6) (hs : s.localData)
    (hr : s.spectral) : GivenD B C := by
  refine ⟨s.family h hall hs hr,?_⟩
  intro q hq t ht
  have hpr := s.p.prime q hq
  have he := s.r.bound h (s.atPrime q hpr t ht) hpr (hs q hpr t ht)
  change _ ≤ ∑ _i : Fin 6, (s.gain q t+s.adjust q t)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

end System

def JetSource : Prop := ∀ A B C : ℕ, D.Input A B C → A<C →
  ∃ (L : Subfield ℂ) (s : System L A B C), s.localData ∧ s.spectral

theorem ofJets (src : JetSource) : OuterD := by
  intro z g d e u v hp _ ho he ha hall
  have h := input hp ho he
  obtain ⟨L,s,hs,hr⟩ := src _ _ _ h ha
  exact s.given h hall hs hr

theorem readJets (src : JetSource) : Cubic.SourceD := sourceD (ofJets src)

end FC.Fibre.D
#check FC.Fibre.D.ofJets
#print axioms FC.Fibre.D.System.actual
#print axioms FC.Fibre.D.System.tail
#print axioms FC.Fibre.D.ofJets
#print axioms FC.Fibre.D.readJets
