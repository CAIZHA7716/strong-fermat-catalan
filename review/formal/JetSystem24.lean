import Measure24
import HeightSum24Full
import HeightSum24Source
import FiniteHeight24

/-! The unaveraged 24-mark comparison. The complex and finite
contributions use the same algebraic rows. All scalar corrections and
the permutation at every place are derived from the root system. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.Project24
open Jet Refined

structure System (K : Type) [Field K] [CharZero K] (t : ℤ) (B C : ℕ) where
  z : K
  w : K
  pair : Eisen z w
  X : Fin 4 → PairIdx 3 → K
  W : Fin 4 → K
  roots : Split4 (((t:ℚ)/C:ℚ):K) X W
  pairs : Paired X
  p : Places B C
  v : ℕ → ℕ → Val K
  normalized : ∀ q, Nat.Prime q → ∀ l∈p.above q, Normal (v q l) q
  positive : ∀ q, Nat.Prime q → ∀ l∈p.above q, 0≤p.weight q l
  embeddings : Finset ℕ
  emb : ℕ → K →+* ℂ
  weight : ℕ → ℝ
  nonneg : ∀ k∈embeddings, 0≤weight k
  mass : ∑ k∈embeddings, weight k=1
  raw : Quad → ℕ → ℕ → ℝ

namespace System
variable {K : Type} [Field K] [CharZero K] {a b c n B C : ℕ} {t : ℤ}

section
variable (s : System K t B C)

def row (i : Quad) (q l : ℕ) := bottom (s.v q l) s.z s.w (s.X i.1 i.2)
def adjust (i : Quad) (q l : ℕ) := extra (s.v q l) s.z s.w (s.X i.1 i.2)
def arch (i : Quad) := ∑ k∈s.embeddings,
  s.weight k * Infinity24.atEmb (s.emb k) s.z s.w (s.X i.1 i.2)
def gain (i : Quad) := FeeBridge.perUnit Gain.f (s.raw i)

def onSupport := ∀ q∈s.p.S, ∀ l∈s.p.above q,
  ∃ (E : Type) (_ : Field E) (j : Lift (s.v q l) E), ∀ i : Quad,
    Columns j Gain.f q s.z s.w (s.X i.1 i.2) (menu24 (B.factorization q)) (s.gain i q l)
def offSupport := ∀ i : Quad, Tail.Local s.p s.v s.z s.w (s.X i.1 i.2) Gain.f (s.raw i)
def spectral := ∀ i : Quad, Tail.Irrational s.z (s.X i.1 i.2) →
    FeeBridge.AllPrimes s.p Gain.f (s.raw i) (s.arch i-Tail.sumAll s.p (s.row i))

theorem row_identity (hp : Primitive (a^2) B C) (ht : t.natAbs=B)
    (hC : ∀ q, C.factorization q=0 ∨ 13≤C.factorization q)
    (q : ℕ) (hq : q.Prime) (l : ℕ) (hl : l∈s.p.above q) :
    (∑ i, (s.adjust i q l-s.row i q l)) =
      (C.factorization q:ℝ)-(if q=2 then 24*Mahler.credit (C.factorization 2) else 0) :=
  finite_cost (s.normalized q hq l hl) hq hp.2.1 hp.2.2.1 (hC q) ht
    hp.2.2.2.2.2.1 s.roots s.z s.w

end

variable (s : System K t (b^3) (c^n))

theorem tests (hn : 13≤n) (hp : Primitive (a^2) (b^3) (c^n))
    (ht : t.natAbs=b^3) (heq : (((c^n:ℕ):ℤ)-t).natAbs=a^2)
    (hs : s.onSupport) : FeeBridge.Reads s.p s.gain s.adjust Test.t24 := by
  intro q hq l hl
  obtain ⟨E,inst,j,cols⟩ := hs q hq l hl
  let u : View K E q t (c^n) := ⟨s.v q l,s.normalized q (s.p.prime q hq) l hl,
    j,s.z,s.w,s.pair,s.W,s.X,s.roots⟩
  exact u.measured (G:=fun i => s.gain i q l) (s.p.prime q hq) hn hp ht heq s.pairs cols

theorem provideTests (hn : 13≤n) (hp : Primitive (a^2) (b^3) (c^n))
    (ht : t.natAbs=b^3) (heq : (((c^n:ℕ):ℤ)-t).natAbs=a^2) (hall : All24 t (c^n))
    (hs : s.onSupport) (ho : s.offSupport) (sp : s.spectral) :
    Test.Admits (b^3) (c^n) (arch24 t (c^n)) (Fees.fee Fees.F) Test.t24 := by
  have h := Infinity24.all_raw hp ht heq s.pair s.roots hall s.normalized
    s.positive s.arch s.raw ho sp
  exact Infinity24.admit_raw hp.2.2.1 (order_ge (by omega : 6≤n) c 2)
    s.pair s.roots s.emb s.embeddings s.weight s.nonneg s.mass s.p s.row s.adjust
    (fun q hq l hl => (s.row_identity hp ht (order_ge hn c) q (s.p.prime q hq) l hl).le)
    s.raw h (s.tests hn hp ht heq hs)

end System
end FC.Fibre.Project24
#print axioms FC.Fibre.Project24.System.tests
#print axioms FC.Fibre.Project24.System.provideTests
