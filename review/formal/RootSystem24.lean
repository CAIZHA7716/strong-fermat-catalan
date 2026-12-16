import RootSystem24Field
import NumberFieldArch
import Spectral24

/-! Fixed, distinct labels on a finite Galois field.  The spectral source
can now be supplied on this particular field, with the actual uniform mean
over all of its complex embeddings. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Fibre.Project24.Roots
open Jet Refined

def subfield (j : ℚ) : Subfield ℂ := (extension j).toSubfield

instance numberSubfield (j : ℚ) : NumberField (subfield j) := numberField j
instance galoisSubfield (j : ℚ) : IsGalois ℚ (subfield j) := galois j

def canonical (j : ℚ) : Table (subfield j) j := table j

variable {t : ℤ} {A B N : ℕ}

theorem parameter (hp : Primitive A B N) (ht : t.natAbs=B)
    (he : ((N:ℤ)-t).natAbs=A) : (t:ℚ)/N≠0 ∧ (t:ℚ)/N≠1 := by
  have ht0 : t≠0 := by have := hp.2.1; omega
  have htN : t≠(N:ℤ) := by have := hp.1; omega
  have hn : (N:ℚ)≠0 := by exact_mod_cast hp.2.2.1.ne'
  exact ⟨div_ne_zero (by exact_mod_cast ht0) hn,
    fun h => htN (by exact_mod_cast (div_eq_one_iff_eq hn).mp h)⟩

theorem canonical_injective (hp : Primitive A B N) (ht : t.natAbs=B)
    (he : ((N:ℤ)-t).natAbs=A) :
    Function.Injective (canonical ((t:ℚ)/N)).coord :=
  (canonical _).injective (parameter hp ht he).1 (parameter hp ht he).2

theorem realize (s : Spectral.PlacesData (subfield ((t:ℚ)/N)) B N)
    (h : let u := canonical ((t:ℚ)/N); OnRoots s u.z (u.z^2) u.X) :
    Realization t B N := by
  let u := canonical ((t:ℚ)/N)
  exact ⟨_,s,u.z,u.z^2,u.X,u.W,u.pair,u.split,u.paired,h⟩

def OnCanonical (t : ℤ) (B N : ℕ) : Prop :=
  let u := canonical ((t:ℚ)/N)
  ∃ (p : Places B N) (v : ℕ → ℕ → Val (subfield ((t:ℚ)/N)))
    (hv : ∀ q : ℕ, q.Prime → ∀ l∈p.above q, Jet.Normal (v q l) q)
    (hw : ∀ q : ℕ, q.Prime → ∀ l∈p.above q, 0≤p.weight q l),
    OnRoots (Spectral.Arch.places p v hv hw) u.z (u.z^2) u.X

theorem toRealization (h : OnCanonical t B N) : Realization t B N := by
  obtain ⟨p,v,hv,hw,h⟩ := h
  exact realize (Spectral.Arch.places p v hv hw) h

theorem canonical_source {k : ℕ}
    (src : ∀ a b c n : ℕ, k≤n → Primitive (a^2) (b^3) (c^n) →
      mx (a^2) (b^3) (c^n) ≤ 2*b^3 →
      ∀ t : ℤ, t.natAbs=b^3 → (((c^n:ℕ):ℤ)-t).natAbs=a^2 →
        OnCanonical t (b^3) (c^n)) : Source k :=
  fun a b c n hn hp hm t ht he => toRealization (src a b c n hn hp hm t ht he)

end FC.Fibre.Project24.Roots
#print axioms FC.Fibre.Project24.Roots.numberSubfield
#print axioms FC.Fibre.Project24.Roots.galoisSubfield
#print axioms FC.Fibre.Project24.Roots.canonical_injective
#print axioms FC.Fibre.Project24.Roots.canonical_source
