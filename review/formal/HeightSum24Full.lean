import HeightSum24Marks
import GoodUse

/-! Truncate a 24-point comparison only after proving regularity,
vanishing of the row minimum and nonnegativity of the raw tail. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Fibre.Infinity24
open Jet
variable {K : Type} [Field K] [CharZero K] {z w : K}
    {a B C : ℕ} {t : ℤ} {X : Fin 4 → PairIdx 3 → K} {W : Fin 4 → K}
    {p : Places B C} {v : ℕ → ℕ → Val K}

theorem irrational (pair : Eisen z w) (h : Split4 (((t:ℚ)/C:ℚ):K) X W)
    (hall : Refined.All24 t C) (i : Quad) : Tail.Irrational z (X i.1 i.2) := by
  intro φ
  apply hall _ _ (eisen_image pair φ).1
  have hf := h.six_fibre i.1 i.2
  unfold Poles.fibre at hf
  simpa only [Mark.fiber24,map_sub,map_pow,map_one,map_ofNat,map_mul,map_ratCast] using
    congrArg φ hf

theorem filled (hb : 0<B) (hc : 0<C) (ha : 0<a) (ht : t.natAbs=B)
    (heq : ((C:ℤ)-t).natAbs=a^2) (h : Split4 (((t:ℚ)/C:ℚ):K) X W)
    (nv : ∀ q : ℕ, q.Prime → ∀ i∈p.above q, Normal (v q i) q) (i : Quad) :
    Tail.Filled p v (X i.1 i.2) := by
  intro q hq hs l hl
  obtain ⟨h₂,h₃,hB,hC⟩ := Tail.away p hb hc hq hs
  have hv := nv q hq l hl
  have s := good_scale hv h₂ h₃
  have hf := h.six_fibre i.1 i.2
  have hj := ratio_val hv hb hc ht
  rw [hB,hC,Nat.cast_zero,sub_zero] at hj
  have hw := fibre_unit s hf hj le_rfl
  refine ⟨s,(hw.unit_root (by decide)).ge,?_⟩
  intro E _ J
  exact good_unit hv hq h₂ h₃ hb hc ha ht heq hB hC J hf

section
variable (hp : Primitive (a^2) B C) (ht : t.natAbs=B) (heq : ((C:ℤ)-t).natAbs=a^2)
    (pair : Eisen z w) (h : Split4 (((t:ℚ)/C:ℚ):K) X W) (hall : Refined.All24 t C)
    (nv : ∀ q : ℕ, q.Prime → ∀ i∈p.above q, Normal (v q i) q)
    (pos : ∀ q : ℕ, q.Prime → ∀ i∈p.above q, 0≤p.weight q i)
    (inf : Quad → ℝ) (raw : Quad → ℕ → ℕ → ℝ)
    (loc : ∀ i : Quad, Tail.Local p v z w (X i.1 i.2) Gain.f (raw i))

include hp ht heq pair h hall nv pos loc in
theorem all_raw (sp : ∀ i : Quad, Tail.Irrational z (X i.1 i.2) →
    FeeBridge.AllPrimes p Gain.f (raw i)
      (inf i-Tail.sumAll p (fun q l => bottom (v q l) z w (X i.1 i.2)))) :
    ∀ i : Quad, FeeBridge.RawAt p Gain.f (raw i)
      (inf i-total p (fun q l => bottom (v q l) z w (X i.1 i.2))) := by
  have ha : 0<a := Nat.pos_of_ne_zero (fun he => by have hh := hp.1; simp [he] at hh)
  intro i
  exact Tail.truncate FeeBridge.match_f pair Positive.supported_f pos
    (filled hp.2.1 hp.2.2.1 ha ht heq h nv i) (loc i) (sp i (irrational pair h hall i))

include hp ht heq pair h hall nv pos loc in
theorem restricted_raw (sp : ∀ i : Quad, Tail.Irrational z (X i.1 i.2) →
    FeeBridge.AllPrimes p Gain.f (raw i)
      (inf i-total p (fun q l => bottom (v q l) z w (X i.1 i.2)))) :
    ∀ i : Quad, FeeBridge.RawAt p Gain.f (raw i)
      (inf i-total p (fun q l => bottom (v q l) z w (X i.1 i.2))) := by
  apply all_raw hp ht heq pair h hall nv pos inf raw loc
  intro i hi
  have ha : 0<a := Nat.pos_of_ne_zero (fun he => by have hh := hp.1; simp [he] at hh)
  rw [Tail.sum_eq pair (filled hp.2.1 hp.2.2.1 ha ht heq h nv i)]
  exact sp i hi
end

end FC.Fibre.Infinity24
#print axioms FC.Fibre.Infinity24.irrational
#print axioms FC.Fibre.Infinity24.filled
#print axioms FC.Fibre.Infinity24.all_raw
#print axioms FC.Fibre.Infinity24.restricted_raw
