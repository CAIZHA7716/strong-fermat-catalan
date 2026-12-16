import HeightSum24Source
import RowHeight
import PositiveGainRaw
import JetDepth

/-! Shared tail argument in Eisenstein coordinates. It works for every
supported order profile. At an unweighted chart with integral first
coefficient the separated lower bound vanishes for every frequency. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Fibre.Tail
open Jet
variable {K E : Type} [Field K] [Field E] {z w x : K}
    {ν : Val K} {j : Lift ν E} {P : Gain.Profile} {g a : ℝ}
    {B C q : ℕ} {p : Places B C} {v : ℕ → ℕ → Val K} {raw : ℕ → ℕ → ℝ}

theorem vanish (h : Scale ν a 0) (pair : Eisen z w) (hx : Ge ν x 0) :
    bottom ν z w x=0 := by
  have he := bottom_eq h pair x
  have h₁ : Ge ν (1-x) (bottom ν z w x) := Eq.trans_le he.symm (min_le_left _ _)
  have h₂ : Ge ν (z-w*x) (bottom ν z w x) := Eq.trans_le he.symm (min_le_right _ _)
  have h₃ := h₂.sub (((cube_unit ν pair.right).ge.mul h₁).down (by simp))
  rw [show z-w*x-w*(1-x)=z-w by ring] at h₃
  have hr := pair.rho h
  rw [zero_div] at hr
  exact le_antisymm (h₃.bound hr) (bottom_bound h pair ((val_one ν).ge.sub hx) (by norm_num))

theorem separated {t : ℝ} (ht : 1≤t) (h : Zero.Valid P t 0 0 g) : 0≤g := by
  obtain ⟨_,_,hm,s,hg⟩ := h
  have hiso (n : ℕ) : Zero.isolated 0 0 n=0 := by
    simp [Zero.isolated,Gain.I₁,Gain.I₂]
  have hr : 0≤Zero.raw s 1 t := by
    have hh := Zero.part s (L:=0) le_rfl ht le_rfl (by
      intro u hu hv
      simpa only [hiso,zero_div,zero_add] using (s.pivot u hu.le hv).separate)
    simpa only [zero_mul] using hh
  exact (div_nonneg hr hm.le).trans hg

def Sample (ν : Val K) (z w x : K) (P : Gain.Profile) (q : ℕ) (g : ℝ) :=
  ∃ (E : Type) (_ : Field E) (j : Lift ν E),
    ∀ y, Jet.Row z w x y → Ge ν y 0 → Zero.Reading j y P q g

theorem raw_nonneg {i : ℕ} (hq : q.Prime) (hs : Positive.Supported P)
    (s : Scale ν a 0) (pair : Eisen z w)
    (d : ∀ {E : Type} [Field E] (j : Lift ν E), Reg j x 0)
    (read : Sample ν z w x P q (FeeBridge.perUnit P raw q i)) : 0≤raw q i := by
  obtain ⟨E,f,j,r⟩ := read
  obtain ⟨y,hr,hge,hd⟩ := chart_unit s pair (d j).1 (d j).2 le_rfl
  have h2 : (2:ℝ)≤q := by exact_mod_cast hq.two_le
  have hg := separated (by linarith : (1:ℝ)≤q) ((r y hr hge).valid h2 hs hge hd le_rfl le_rfl)
  have hl : 0<lg q := Real.log_pos (by exact_mod_cast hq.one_lt)
  simpa only [zero_mul] using (le_div_iff₀ (mul_pos hs.mass_pos hl)).mp hg

theorem away (p : Places B C) (hb : 0<B) (hc : 0<C) (hq : q.Prime) (hs : q∉p.S) :
    q≠2 ∧ q≠3 ∧ B.factorization q=0 ∧ C.factorization q=0 := by
  refine ⟨fun e => hs (e.symm ▸ p.two),fun e => hs (e.symm ▸ p.three),?_,?_⟩
  · exact Nat.factorization_eq_zero_of_not_dvd (fun h =>
      hs (p.left (Nat.mem_primeFactors.mpr ⟨hq,h,hb.ne'⟩)))
  · exact Nat.factorization_eq_zero_of_not_dvd (fun h =>
      hs (p.right (Nat.mem_primeFactors.mpr ⟨hq,h,hc.ne'⟩)))

def Local (p : Places B C) (v : ℕ → ℕ → Val K) (z w x : K) (P : Gain.Profile)
    (raw : ℕ → ℕ → ℝ) := ∀ q : ℕ, q.Prime → q∉p.S → ∀ i∈p.above q,
      Sample (v q i) z w x P q (FeeBridge.perUnit P raw q i)

def Filled (p : Places B C) (v : ℕ → ℕ → Val K) (x : K) :=
  ∀ q : ℕ, q.Prime → q∉p.S → ∀ i∈p.above q,
    Scale (v q i) 0 0 ∧ Ge (v q i) x 0 ∧
    ∀ {E : Type} [Field E] (j : Lift (v q i) E), Reg j x 0

theorem outside (pair : Eisen z w) (hs : Positive.Supported P)
    (positive : ∀ q : ℕ, q.Prime → ∀ i∈p.above q, 0≤p.weight q i)
    (clean : Filled p v x) (loc : Local p v z w x P raw) :
    FeeBridge.Outside p raw := by
  apply FeeBridge.outside_of_local
  intro q hq h i hi
  obtain ⟨s,_,hd⟩ := clean q hq h i hi
  exact ⟨positive q hq i hi,raw_nonneg hq hs s pair hd (loc q hq h i hi)⟩

def sumAll (p : Places B C) (f : ℕ → ℕ → ℝ) :=
  ∑' q : ℕ, if q.Prime then weighted p f q*lg q else 0

theorem row_outside (pair : Eisen z w) (clean : Filled p v x)
    (hq : q.Prime) (h : q∉p.S) (i : ℕ) (hi : i∈p.above q) :
    bottom (v q i) z w x=0 := by
  obtain ⟨s,hx,_⟩ := clean q hq h i hi
  exact vanish s pair hx

theorem sum_eq (pair : Eisen z w) (clean : Filled p v x) :
    sumAll p (fun q i => bottom (v q i) z w x) =
      total p (fun q i => bottom (v q i) z w x) := by
  unfold sumAll total
  rw [tsum_eq_sum (s:=p.S) (by
    intro q h
    by_cases hq : q.Prime
    · rw [ite_eq_left hq,weighted,Finset.sum_eq_zero (fun i hi =>
        mul_eq_zero_of_right _ (row_outside pair clean hq h i hi)),zero_mul]
    · rw [ite_eq_right hq])]
  exact Finset.sum_congr rfl fun q hq => ite_eq_left (p.prime q hq)

theorem truncate {L : List Fees.Interval} {inf : ℝ} (m : FeeBridge.Match P L)
    (pair : Eisen z w) (hs : Positive.Supported P)
    (positive : ∀ q : ℕ, q.Prime → ∀ i∈p.above q, 0≤p.weight q i)
    (clean : Filled p v x) (loc : Local p v z w x P raw)
    (sp : FeeBridge.AllPrimes p P raw (inf-sumAll p (fun q i => bottom (v q i) z w x))) :
    FeeBridge.RawAt p P raw (inf-total p (fun q i => bottom (v q i) z w x)) := by
  rw [sum_eq pair clean] at sp
  exact FeeBridge.restrict m sp (outside pair hs positive clean loc)

end FC.Fibre.Tail
#print axioms FC.Fibre.Tail.row_outside
#print axioms FC.Fibre.Tail.separated
#print axioms FC.Fibre.Tail.outside
#print axioms FC.Fibre.Tail.sum_eq
#print axioms FC.Fibre.Tail.truncate
