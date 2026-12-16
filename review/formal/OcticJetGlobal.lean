import OcticJets
import FeeBridgeTail

/-! For the octic cover, take the logarithmic height of the true
homogeneous row. Prove that all discarded primes have zero row
content and nonnegative gain before restricting the comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.Octic
open Jet Gain Mark

variable {K : Type} [Field K] {v : Val K} {x z B q : ℕ} {U : ℂ} {hz : 0<z}
namespace Root
variable (r : Root K B z)

def content (v : Val K) := (r.minRow v).untop₀

theorem actual (hv : Place v q) : r.minRow v=↑(r.content v) := by
  have hn : r.minRow v≠⊤ := by
    intro h
    have hx : v r.X=⊤ := top_unique (h ▸ min_le_left _ _)
    have hy : v r.Y=⊤ := top_unique (h ▸ min_le_right _ _)
    have h0 : r.X=0 := by
      by_contra e
      obtain ⟨d,hd⟩ := Jet.finite v e
      exact WithTop.coe_ne_top ((Eq.symm hd).trans hx)
    have hu : r.U=1 := (sub_eq_zero.mp h0).symm
    have h1 : Eqv v r.Y (e q) := by
      rw [Y,hu,one_add_one_eq_two]
      simpa using (val_i v r.hi).mul hv.two
    exact WithTop.coe_ne_top ((Eq.symm h1).trans hy)
  obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp hn
  unfold content
  rw [←hd,WithTop.untop₀_coe]

def rational (φ : K →+* ℂ) : Prop :=
  ∃ a b : ℚ, (a≠0 ∨ b≠0) ∧ (a:ℂ)*φ r.Y=b*φ r.X

theorem irrational (φ : K →+* ℂ) (hall : Sums.all8 B (z^4)) : ¬ r.rational φ := by
  rintro ⟨a,b,he,hab⟩
  have hi : (φ r.i)^2=Complex.I^2 := by
    rw [←map_pow,r.hi,map_neg,map_one,pow_two,Complex.I_mul_I]
  rw [Y,X,map_mul,map_add,map_sub,map_one] at hab
  apply hall (φ r.U) (r.mapped φ)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with e|e
  · exact ⟨a,b,he,by rw [e,←mul_assoc] at hab;exact hab⟩
  · exact ⟨-a,b,by simpa using he,by rw [e] at hab;rw [Rat.cast_neg];linear_combination hab⟩

variable [CharZero K]

theorem out_row (h : Input x z B) (hv : Place v q) (hq : q.Prime)
    (hc : m q (z^4)=0) (h₂ : q≠2) : r.content v=0 := by
  have hu := r.vu_unit h hv hq hc
  have he := r.actual hv
  have hn : 0≤r.content v := by
    have hh := r.height h hv hq hu
    have h₀ := WithTop.coe_le_coe.mp ((le_min hh.1 hh.2).trans he.le)
    simpa [e,h₂,hc] using h₀
  have hx : Ge v r.X (r.content v) := Eq.trans_le he.symm (min_le_left _ _)
  have hy : Ge v r.Y (r.content v) := Eq.trans_le he.symm (min_le_right _ _)
  have hi := val_i v r.hi
  have hw := hx.add ((hi.inv.ge.mul hy).down (by simp))
  rw [X,Y,inv_mul_cancel_left₀ hi.ne,show 1-r.U+(1+r.U)=2 by ring] at hw
  have ht := WithTop.coe_le_coe.mp (le_trans hw hv.two.le)
  exact le_antisymm (by simpa [e,h₂] using ht) hn

theorem out_gain {g : ℝ} (h : Input x z B) (hv : Place v q) (hq : q.Prime)
    (hb : m q B=0) (h₂ : q≠2) (hs : r.Sample v q g) : 0≤g := by
  have hq' : (2:ℝ)≤q := by exact_mod_cast hq.two_le
  obtain ⟨E,inst,j,hr⟩ := hs
  rw [ite_eq_left hb] at hr
  obtain ⟨s,ha,hc,hd⟩ := r.zero h hv hq hb
  have hz := (hr s ha hc).valid hq' Positive.supported_f3 hc
    (hd j) le_rfl (neg_nonpos.mpr (loss_nonneg q z))
  exact Zero.no_loss hq' (P:=f3) (by simpa [loss,h₂] using hz)

end Root

structure AllSystem (K : Type) [Field K] [CharZero K] (B z : ℕ) (hz : 0<z) (U : ℂ) where
  r : Root K B z
  anchor : K →+* ℂ
  link : anchor r.i=Complex.I ∧ anchor r.U=U
  p : Places B (z^4)
  v : ℕ → ℕ → Val K
  atPrime : ∀ q, Nat.Prime q → ∀ t∈p.above q, Place (v q t) q
  positive : ∀ q, Nat.Prime q → ∀ t∈p.above q, 0≤p.weight q t
  places : Finset ℕ
  emb : ℕ → (K →+* ℂ)
  weight : ℕ → ℝ
  nonneg : ∀ t ∈ places, 0≤weight t
  mass : ∑ t ∈ places, weight t=1
  raw : PairIdx 4 → ℕ → ℕ → ℝ

namespace AllSystem
variable [CharZero K] (s : AllSystem K B z hz U)

def gain (i : PairIdx 4) := FeeBridge.perUnit f3 (s.raw i)
def row (i : PairIdx 4) (q t : ℕ) := (s.r.mark hz i).content (s.v q t)
def height (i : PairIdx 4) :=
  (∑ t∈s.places, s.weight t * (s.r.mark hz i).infinity (s.emb t))-total s.p (s.row i)

def localData : Prop := ∀ i q, Nat.Prime q → ∀ t∈s.p.above q,
  (s.r.mark hz i).Sample (s.v q t) q (s.gain i q t)

def spectral : Prop := ∀ i, (∀ φ : K →+* ℂ, ¬(s.r.mark hz i).rational φ) →
  FeeBridge.AllPrimes s.p f3 (s.raw i) (s.height i)

theorem outside (h : Input x z B) (hq : q.Prime) (ho : q∉s.p.S) :
    m q B=0 ∧ m q (z^4)=0 ∧ q≠2 := by
  refine ⟨?_,?_,fun he => ho (he.symm ▸ s.p.two)⟩
  · by_contra hh
    exact ho (s.p.left (Nat.mem_primeFactors.mpr ⟨hq,m_ne hh,h.hb.ne'⟩))
  · by_contra hh
    exact ho (s.p.right (Nat.mem_primeFactors.mpr ⟨hq,m_ne hh,h.hp.2.1.ne'⟩))

theorem out_row (h : Input x z B) (i : PairIdx 4) (hq : q.Prime) (ho : q∉s.p.S)
    (t : ℕ) (ht : t∈s.p.above q) : s.row i q t=0 := by
  obtain ⟨_,hc,h₂⟩ := s.outside h hq ho
  exact (s.r.mark hz i).out_row h (s.atPrime q hq t ht) hq hc h₂

theorem tail (h : Input x z B) (hs : s.localData) (i : PairIdx 4) :
    FeeBridge.Outside s.p (s.raw i) := by
  apply FeeBridge.outside_of_local
  intro q hq ho t ht
  refine ⟨s.positive q hq t ht,?_⟩
  obtain ⟨hb,_,h₂⟩ := s.outside h hq ho
  have hg := (s.r.mark hz i).out_gain h (s.atPrime q hq t ht) hq hb h₂ (hs i q hq t ht)
  have hl : 0<lg q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hm : 0<(Gain.mass f3:ℝ) := Positive.supported_f3.mass_pos
  change 0≤s.raw i q t/((Gain.mass f3:ℝ)*lg q) at hg
  simpa only [zero_mul] using (le_div_iff₀ (mul_pos hm hl)).mp hg

def truncate (h : Input x z B) (hall : Sums.all8 B (z^4))
    (hs : s.localData) (hr : s.spectral) : System K B z hz U where
  r := s.r
  anchor := s.anchor
  link := s.link
  p := s.p
  v := s.v
  atPrime q hq := s.atPrime q (s.p.prime q hq)
  places := s.places
  emb := s.emb
  weight := s.weight
  nonneg := s.nonneg
  mass := s.mass
  raw := s.raw
  row := s.row
  actual i q hq t ht := (s.r.mark hz i).actual (s.atPrime q (s.p.prime q hq) t ht)
  spectral i := FeeBridge.restrict FeeBridge.match_f3
    (hr i fun φ => (s.r.mark hz i).irrational φ hall) (s.tail h hs i)

end AllSystem

def AllSource : Prop := ∀ (x z y n : ℕ), 7≤n → ∀ h : Input x z (y^n),
  Sums.all8 (y^n) (z^4) → ∀ U, Fiber8 U (y^n) (z^4) →
  ∃ (L : Subfield ℂ) (s : AllSystem L (y^n) z h.hz U), s.localData ∧ s.spectral

theorem allJets (src : AllSource) : JetSource := by
  intro x z y n hn h hall U hu
  obtain ⟨L,s,hs,hr⟩ := src x z y n hn h hall U hu
  exact ⟨L,s.truncate h hall hs hr,fun i q hq t ht => hs i q (s.p.prime q hq) t ht⟩

theorem ofAll (src : AllSource) : Source := ofJets (allJets src)
theorem readAll (src : AllSource) : Sums.Source8 := readJets (allJets src)

end FC.Fibre.Octic
#print axioms FC.Fibre.Octic.Root.actual
#print axioms FC.Fibre.Octic.AllSystem.out_row
#print axioms FC.Fibre.Octic.AllSystem.tail
#print axioms FC.Fibre.Octic.ofAll
#print axioms FC.Fibre.Octic.readAll
