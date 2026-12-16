import SixJetTests
import SixHeightArch
import FeeBridgeTests

/-! Six-point branch of (2,3,n), n at least 17. The input consists
of the root equations, normalized places, archimedean embeddings, the
all-prime spectral comparison and pointwise readings. In particular,
nothing about the local loss at two or three, the finite tail, or the
height after averaging the marks is supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Six
open Jet

structure System (K : Type) [Field K] (a B C : ℕ) where
  r : Fin 6 → Root K a C
  p : Places C B
  v : ℕ → ℕ → Val K
  atPrime : ∀ q, Nat.Prime q → ∀ t∈p.above q, Normal (v q t) q
  positive : ∀ q, Nat.Prime q → ∀ t∈p.above q, 0≤p.weight q t
  embeddings : Finset ℕ
  emb : ℕ → K →+* ℂ
  weight : ℕ → ℝ
  nonneg : ∀ t∈embeddings, 0≤weight t
  mass : ∑ t∈embeddings, weight t=1
  raw : Fin 6 → ℕ → ℕ → ℝ

variable {K : Type} [Field K] {a b c n B C q : ℕ}

namespace System
variable (s : System K a B C)

def gain (i : Fin 6) := FeeBridge.perUnit Local6.f2 (s.raw i)
def adjust (i : Fin 6) (q t : ℕ) := (s.r i).row (s.v q t)
def height (i : Fin 6) :=
  (∑ k∈s.embeddings, s.weight k * (s.r i).infinity (s.emb k)) - total s.p (s.adjust i)

def localData : Prop :=
  ∀ i q, Nat.Prime q → ∀ t∈s.p.above q,
    (s.r i).Sample (s.v q t) q (s.gain i q t)

def nonrational (i : Fin 6) : Prop :=
  ∀ φ : K →+* ℂ, ¬Mark.RationalPoint (φ (s.r i).z) (φ (s.r i).U)

/-- The finite comparison has the same gains as the full one,
and takes the raw height of the unscaled homogeneous row. -/
def finiteData : Prop :=
  ∀ i, s.nonrational i → FeeBridge.RawAt s.p Local6.f2 (s.raw i) (s.height i)

def spectral : Prop :=
  ∀ i, s.nonrational i → FeeBridge.AllPrimes s.p Local6.f2 (s.raw i) (s.height i)

theorem at_zero (hp : Input a B C) (hq : q.Prime) (h : q∉s.p.S) :
    m q B=0 ∧ m q C=0 ∧ q≠3 := by
  refine ⟨?_,?_,fun he => h (he.symm ▸ s.p.three)⟩
  · by_contra hh
    exact h (s.p.right (Nat.mem_primeFactors.mpr ⟨hq,m_dvd hh,hp.hp.2.1.ne'⟩))
  · by_contra hh
    exact h (s.p.left (Nat.mem_primeFactors.mpr ⟨hq,m_dvd hh,hp.hp.2.2.1.ne'⟩))

theorem actual (hp : Input a B C) (i : Fin 6) (hq : q.Prime)
    (t : ℕ) (ht : t∈s.p.above q) :
    min (s.v q t (s.r i).rowX) (s.v q t (s.r i).rowY) = ↑(s.adjust i q t) :=
  (s.r i).actual hp (s.atPrime q hq t ht)

theorem outside_row (hp : Input a B C) (i : Fin 6) (hq : q.Prime)
    (h : q∉s.p.S) (t : ℕ) (ht : t∈s.p.above q) : s.adjust i q t=0 := by
  obtain ⟨hb,_,h3⟩ := s.at_zero hp hq h
  have hv := s.atPrime q hq t ht
  have sc := normal_at hv
  unfold At at sc
  rw [ite_eq_right h3] at sc
  let r := s.r i
  let w := s.v q t
  obtain ⟨hx,hy⟩ := r.units hp hv hb
  have hr : Eqv w r.R 0 := by simpa using (r.sides hx hy).2
  have he := (eisen r.hz).rho sc
  have hu : Eqv w ((r.z-r.z^2)*r.R) 0 := by simpa using he.mul hr
  have hw := (cube_unit w (eisen r.hz).right).ge
  have h₁ : Ge w r.rowX (s.adjust i q t) := Eq.trans_le (s.actual hp i hq t ht).symm (min_le_left _ _)
  have h₂ : Ge w r.rowY (s.adjust i q t) := Eq.trans_le (s.actual hp i hq t ht).symm (min_le_right _ _)
  have h₃ := h₂.sub ((hw.mul h₁).down (by simp))
  rw [show r.rowY-r.z^2*r.rowX=(r.z-r.z^2)*r.R by unfold Root.rowY Root.rowX;ring] at h₃
  exact le_antisymm (val_nonneg hu h₃) (r.row_nonneg hp hv)

theorem heights (hp : Input a B C) :
    (∑ i, s.height i)+(∑ i, total s.p (s.adjust i)) ≤
      (Fintype.card (Fin 6):ℝ)*outer6 (a^2) C := by
  rw [← Finset.sum_add_distrib]
  apply le_of_eq
  calc
    _ = ∑ _i : Fin 6, outer6 (a^2) C := by
      apply Finset.sum_congr rfl
      intro i _
      rw [height,sub_add_cancel]
      simp_rw [(s.r i).infinity_eq hp]
      rw [←Finset.sum_mul,s.mass,one_mul]
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable [CharZero K]

theorem tail (hp : Input a B C) (hs : s.localData) (i : Fin 6) :
    FeeBridge.Outside s.p (s.raw i) := by
  apply FeeBridge.outside_of_local
  intro q hq h t ht
  refine ⟨s.positive q hq t ht,?_⟩
  obtain ⟨hb,hc,h3⟩ := s.at_zero hp hq h
  have hv := s.atPrime q hq t ht
  obtain ⟨E,f,j,hj⟩ := hs i q hq t ht
  rw [Root.Reading,ite_eq_left hc] at hj
  obtain ⟨x,hx,h₁,h₂⟩ := (s.r i).when_unit hp hv hq j hc hb
  have hn : 0≤e₃ q/2 := div_nonneg (e3bounds q).1 (by norm_num)
  have hp' : (2:ℝ)≤q := by exact_mod_cast hq.two_le
  have hh := Zero.f2_all hp' hn ((hj x hx h₁).valid hp' Positive.supported_f2 h₁ h₂
    le_rfl (neg_nonpos.mpr hn))
  have hg : 0≤s.gain i q t := by simpa [e₃,h3] using hh
  have hl : 0<lg q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hm : 0<(Gain.mass Local6.f2:ℝ) := Positive.supported_f2.mass_pos
  change 0≤s.raw i q t/((Gain.mass Local6.f2:ℝ)*lg q) at hg
  simpa only [zero_mul] using (le_div_iff₀ (mul_pos hm hl)).mp hg

theorem truncate (hp : Input a B C) (hs : s.localData) (hr : s.spectral) : s.finiteData :=
  fun i hi => FeeBridge.restrict FeeBridge.match_f2 (hr i hi) (s.tail hp hs i)

theorem provideTests (hp : Input a B C) (hall : Refined.All6)
    (hb : ∀ q, m q B≠0 → 3≤m q B) (hc : ∀ q, m q C≠0 → 17≤m q C)
    (hs : s.localData) (hr : s.finiteData) :
    Test.Admits C B (outer6 (a^2) C) (Fees.fee Fees.F2) (Test.t6 17) := by
  apply FeeBridge.admit_at FeeBridge.match_f2
  refine ⟨s.p,s.gain,s.adjust,s.height,?_,s.heights hp,?_⟩
  · intro i
    exact FeeBridge.raw_atPlaces FeeBridge.match_f2
      (hr i (fun φ => (s.r i).irrational hp φ hall))
  · intro q hq t ht
    let h := s.p.prime q hq
    refine ⟨Equiv.refl _,?_⟩
    intro i
    exact (s.r i).local_test hp (s.atPrime q h t ht) h (hs i q h t ht) (hb q) (hc q) i

end System

def JetSource : Prop :=
  ∀ a b c n : ℕ, 17≤n → Input a (b^3) (c^n) → b^3<c^n →
    ∃ (L : Subfield ℂ) (s : System L a (b^3) (c^n)), s.localData ∧ s.spectral

theorem tests (src : JetSource) (a b c n : ℕ) (hn : 17≤n)
    (hp : Primitive (a^2) (b^3) (c^n)) (hb : b^3<c^n)
    (he : a^2+b^3=c^n ∨ b^3+c^n=a^2) (hall : Refined.All6) :
    Test.Admits (c^n) (b^3) (outer6 (a^2) (c^n)) (Fees.fee Fees.F2) (Test.t6 17) := by
  let h : Input a (b^3) (c^n) := ⟨hp,he⟩
  obtain ⟨L,s,hs,hr⟩ := src a b c n hn h hb
  refine s.provideTests h hall ?_ ?_ hs (s.truncate h hs hr)
  · intro q hh
    simpa only [Nat.cast_ofNat] using m_ge (k:=3) le_rfl hh
  · intro q hh
    simpa only [Nat.cast_ofNat] using m_ge hn hh

end FC.Fibre.Six
#check FC.Fibre.Six.tests
#print axioms FC.Fibre.Six.System.outside_row
#print axioms FC.Fibre.Six.System.tail
#print axioms FC.Fibre.Six.tests
