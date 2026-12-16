import XJets
import FeeBridgeTail
import RowHeight

/-! Recover the finite input to XJets from the untruncated comparison.
The row minimum is computed from the canonical homogeneous row at every
place, and all local terms outside the finite support are controlled. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Fibre.X
open Jet Gain Mark

variable {K : Type} [Field K] {v : Val K} {n A B C q : ℕ}

namespace Marked
variable (r : Marked K A B C)

def row (v : Val K) := (r.content v).untop₀

theorem actual [CharZero K] (h : Input n A B C) (hv : Normal v q) :
    r.content v=↑(r.row v) := by
  have hn : r.μ≠0 := by intro e;apply (r.p.sides h).1;rw [←r.hm,e];norm_num
  obtain ⟨u,hu⟩ := Jet.finite v hn
  rw [row,content,r.xy.1,r.xy.2,v.map_mul,v.map_mul,min_add_add_left,
    show v r.μ=↑u from hu,bottom_eq (normal_at hv) (eisen r.hz),
    ←WithTop.coe_add,WithTop.untop₀_coe]

theorem outside [CharZero K] (h : Input n A B C) (hv : Normal v q)
    (ha : ν q A=0) (hc : ν q C=0) (h₃ : q≠3) : r.row v=0 := by
  have sc := normal_at hv
  unfold At at sc
  rw [ite_eq_right h₃] at sc
  have ht : Ge v r.p.t 0 := (r.p.tVal h hv).ge.down
    (by linarith only [hc,Octic.m_nonneg q B])
  have h4 : Eqv v (1-r.p.t^4) 0 := by simpa [ha,hc] using r.p.a4 h hv
  obtain ⟨h₁,_⟩ := unit_quad ht h4
  rw [←r.hm] at h₁
  have hm : Eqv v r.μ 0 := by simpa using h₁.root (by decide : 0<3)
  have hu : Eqv v ((r.ζ-r.ζ^2)*r.μ) 0 := by simpa using ((eisen r.hz).rho sc).mul hm
  have hw := (cube_unit v (eisen r.hz).right).ge
  have hx : Ge v r.fst (r.row v) := Eq.trans_le (r.actual h hv).symm (min_le_left _ _)
  have hy : Ge v r.snd (r.row v) := Eq.trans_le (r.actual h hv).symm (min_le_right _ _)
  have he := hy.sub ((hw.mul hx).down (by simp))
  rw [show r.snd-r.ζ^2*r.fst=(r.ζ-r.ζ^2)*r.μ by unfold snd fst;ring] at he
  have hr : 0≤r.row v := by simpa [saved,hc] using r.save h hv (r.actual h hv)
  exact le_antisymm (WithTop.coe_le_coe.mp (le_trans he (le_of_eq hu))) hr

end Marked

structure AllSystem (K : Type) [Field K] (A B C : ℕ) where
  r : Orbit K A B C
  p : Places A B
  extra : C.primeFactors ⊆ p.S
  v : ℕ → ℕ → Val K
  atPrime : ∀ q, Nat.Prime q → ∀ t∈p.above q, Normal (v q t) q
  positive : ∀ q, Nat.Prime q → ∀ t∈p.above q, 0≤p.weight q t
  places : Finset ℕ
  emb : ℕ → (K →+* ℂ)
  weight : ℕ → ℝ
  nonneg : ∀ t ∈ places, 0≤weight t
  mass : ∑ t ∈ places, weight t=1
  raw : Index → ℕ → ℕ → ℝ

namespace AllSystem
variable (s : AllSystem K A B C)

def gain (k : Index) := FeeBridge.perUnit f (s.raw k)
def row (k : Index) (q t : ℕ) := (s.r.point k).row (s.v q t)
def height (k : Index) :=
  (∑ t∈s.places, s.weight t*(s.r.point k).infinity (s.emb t))-total s.p (s.row k)

def localData : Prop := ∀ i q, Nat.Prime q → ∀ t∈s.p.above q,
  (s.r.point i).Sample (s.v q t) q (s.gain i q t)

def spectral : Prop := ∀ i,
  (∀ φ : K →+* ℂ, ¬RationalPoint (φ s.r.ζ) (φ (s.r.point i).U)) →
  FeeBridge.AllPrimes s.p f (s.raw i) (s.height i)

def anchored (r : Orbit ℂ A B C) : Prop :=
  ∃ φ : K →+* ℂ, φ s.r.p.i=r.p.i ∧ φ s.r.p.t=r.p.t ∧ φ s.r.ζ=r.ζ ∧
    ∀ a b, φ (s.r.u a b)=r.u a b ∧ φ (s.r.μ a b)=r.μ a b

theorem outside (h : Input n A B C) (hq : q.Prime) (ho : q∉s.p.S) :
    ν q A=0 ∧ ν q C=0 ∧ q≠2 ∧ q≠3 := by
  refine ⟨?_,?_,fun he => ho (he.symm ▸ s.p.two),fun he => ho (he.symm ▸ s.p.three)⟩
  · by_contra hh
    exact ho (s.p.left (Nat.mem_primeFactors.mpr ⟨hq,Octic.m_ne hh,h.hp.1.ne'⟩))
  · by_contra hh
    exact ho (s.extra (Nat.mem_primeFactors.mpr ⟨hq,Octic.m_ne hh,h.hp.2.2.1.ne'⟩))

variable [CharZero K]

theorem tail (h : Input n A B C) (hs : s.localData) (i : Index) :
    FeeBridge.Outside s.p (s.raw i) := by
  apply FeeBridge.outside_of_local
  intro q hq ho t ht
  refine ⟨s.positive q hq t ht,?_⟩
  obtain ⟨ha,hc,h₂,h₃⟩ := s.outside h hq ho
  have hv := s.atPrime q hq t ht
  have hh := (s.r.point i).idle h hv hq ha ((s.r.point i).actual h hv) (hs i q hq t ht)
  have ha' : A.factorization q=0 := by unfold ν Octic.m at ha;exact_mod_cast ha
  have hg : 0≤s.gain i q t := by
    simpa [Cubic.lowerX,ha',h₂,h₃,saved,hc,(s.r.point i).outside h hv ha hc h₃] using hh
  have hl : 0<lg q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hm : 0<(Gain.mass f:ℝ) := Positive.supported_f.mass_pos
  change 0≤s.raw i q t/((Gain.mass f:ℝ)*lg q) at hg
  simpa only [zero_mul] using (le_div_iff₀ (mul_pos hm hl)).mp hg

def truncate (h : Input n A B C) (hs : s.localData) (hr : s.spectral) : System K A B C where
  r := s.r
  p := s.p
  extra := s.extra
  v := s.v
  atPrime q hq := s.atPrime q (s.p.prime q hq)
  places := s.places
  emb := s.emb
  weight := s.weight
  nonneg := s.nonneg
  mass := s.mass
  raw := s.raw
  row := s.row
  actual i q hq t ht := (s.r.point i).actual h (s.atPrime q (s.p.prime q hq) t ht)
  spectral i := FeeBridge.restrict FeeBridge.match_f
    (hr i fun φ => (s.r.point i).nonrational φ h) (s.tail h hs i)

end AllSystem

def AllSource : Prop := ∀ n A B C, Input n A B C → ∀ r : Orbit ℂ A B C, r.p.i=Complex.I →
  (∀ i, ¬RationalPoint r.ζ (r.point i).U) →
  ∃ (L : Subfield ℂ) (s : AllSystem L A B C), s.anchored r ∧ s.localData ∧ s.spectral

theorem allJets (src : AllSource) : JetSource := by
  intro n A B C h r hi hn
  obtain ⟨L,s,ha,hs,hr⟩ := src n A B C h r hi hn
  exact ⟨L,s.truncate h hs hr,ha,fun i q hq t ht => hs i q (s.p.prime q hq) t ht⟩

theorem ofAll (src : AllSource) : Source := ofJets (allJets src)
theorem readAll (src : AllSource) : Cubic.SourceX := readJets (allJets src)

end FC.Fibre.X
#print axioms FC.Fibre.X.Marked.actual
#print axioms FC.Fibre.X.AllSystem.tail
#print axioms FC.Fibre.X.ofAll
#print axioms FC.Fibre.X.readAll
