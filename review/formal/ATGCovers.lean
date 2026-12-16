import ATGEisen
import RootSystem12Canonical
import RootSystem24Finite
import RootSystemSix
import JetAssembly

/-! One field-level law for the standard twelve marks, their
fourth-power variant, the 24-point cover and the six-point cover. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.ATG
open Jet Spectral Refined

theorem Principle.twelve (h : Principle) (r : Project12.Schedule)
    (hs : Positive.Supported r.profile) (B N : ℕ) (j : ℚ) :
    Project12.Realization r B N j := by
  let t := Project12.Roots.canonical j
  let s := Finite.places (Project12.Roots.subfield j) B N
  apply Project12.Roots.realize r s
  exact (h (Project12.Roots.subfield j)).affine B N (Project12.menuAt r B)
    (Project12.extraAt B) t.hz t.points hs

theorem Principle.wide (h : Principle) : Project12.WideSource := by
  intro p a B N hp hb hc hd he u hu
  exact h.twelve _ (Positive.supported_plan p) B N u

theorem Principle.fourth (h : Principle) : Project12.FourthSource := by
  intro n a f d e x y hn hp u hu
  exact h.twelve _ Positive.supported_f _ _ u

theorem Principle.twentyFour (h : Principle) (t : ℤ) (B N : ℕ) :
    Project24.Roots.Actual t B N := by
  let u := Project24.Roots.canonical ((t:ℚ)/N)
  exact (h (Project24.Roots.subfield ((t:ℚ)/N))).affine B N
    (fun q => menu24 (B.factorization q)) (fun _ => False) u.hz
    (fun i : Quad => u.X i.1 i.2) Positive.supported_f

theorem Principle.high (h : Principle) (k : ℕ) : Project24.Source k :=
  Project24.Roots.actual_source (fun _ _ _ _ _ _ _ t _ _ => h.twentyFour t _ _)

theorem Principle.six (h : Principle) {a B N : ℕ} (hp : Six.Input a B N) :
    Six.Realization a B N := by
  let r := Six.Roots.canonical hp
  apply Six.Roots.realize hp (Finite.places (Six.Roots.subfield a N) N B)
  exact (h (Six.Roots.subfield a N)).eisen r.sidesAt N B 1
    (Six.menu N) (fun _ => False) (fun _ => r.right_ne hp) Positive.supported_f2

theorem Principle.cubic (h : Principle) : Spectra23 :=
  ⟨h.high 17,fun _ _ _ _ _ hp _ => h.six hp⟩

theorem Principle.height (h : Principle) {a b c n : ℕ}
    (hn : 17≤n) (hp : Primitive (a^2) (b^3) (c^n)) :
    max (b^3) (c^n) < 2^(if n=17 then 258 else 221 : ℕ) ∧
    mx (a^2) (b^3) (c^n) < 2^(if n=17 then 259 else 222 : ℕ) :=
  h.cubic.height hn hp

theorem Principle.pq (h : Principle) {p q : ℕ} (hp : 5≤p) (hq : 7≤q) :
    Excludes 2 p q := h.wide.high hp hq

theorem Principle.both (h : Principle) {p q : ℕ} (hp : 6≤p) (hq : 6≤q) :
    Excludes 2 p q := h.wide.both hp hq

end FC.Fibre.ATG
#check FC.Fibre.ATG.Principle.height
#check FC.Fibre.ATG.Principle.pq
#print axioms FC.Fibre.ATG.Principle.height
#print axioms FC.Fibre.ATG.Principle.fourth
#print axioms FC.Fibre.ATG.Principle.both
