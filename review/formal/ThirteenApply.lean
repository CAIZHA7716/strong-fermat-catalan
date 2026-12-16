import ThirteenChoice
import SignedApplication
import ThirteenCost

/-! The single-mark assumption is unchanged. The atlas presented
on each finite place also supplies the sharper chart readings. -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
noncomputable section
namespace FC.Thirteen
open Jet Fibre Fibre.Spectral

variable {K I : Type} [Field K] [NumberField K]
    {T : ATG.Atlas K} {z : K} (B N : ℕ) (X : I → K) (M : ℕ → Choice.Menu)

theorem localData (hl : ATG.Local.Presented T) :
    LocalData (Finite.places K B N) z (z^2) X M (ATG.evaluate T u) := by
  intro q hq l hl'
  obtain ⟨E,inst,j,A,ringA,domA,p,hr⟩ := hl q hq l hl'
  have hv := ATG.Local.prime_value hq j
  refine ⟨E,inst,j,?_⟩
  intro i a ha
  obtain ⟨r,hY,hD,ht⟩ := hr (Choice.chart a) (Choice.integral ha).1
  refine Reading.of_chart hq hv hY hD ht ?_
  have hlog : 0<lg q := Real.log_pos (by exact_mod_cast hq.one_lt)
  unfold Choice.normed ATG.evaluate ATG.value
  rw [mul_div_mul_right _ _ hlog.ne']

theorem compare (hz : z^2+z+1=0) (hg : ATG.globalLaw T) :
    Comparison (Finite.places K B N) z (z^2) X u M (fun _ => False) (ATG.evaluate T u) := by
  let r := affine hz X
  let s := Finite.places K B N
  have sp := ATG.globalEisen r B N 1 M (fun _ => False) (fun _ => one_ne_zero) supported hg
  intro i hi pick ha
  have hh : Tail.Irrational (affine hz X).z ((affine hz X).U i) := by
    rw [affine_u]
    exact hi
  rw [← affine_whole s hz X i]
  apply sp i hh pick
  apply (affine hz X).permit s M (fun _ => False) (fun _ => one_ne_zero)
  unfold EisenRows.allowedAt
  rw [affine_u]
  exact ha

open Project24

def Spectra {L : Type} [Field L] [CharZero L] {B N : ℕ} {t : ℤ}
    (s : System L t B N) :=
  (∀ q∈s.p.S, ∀ l∈s.p.above q, ∃ (E : Type) (_ : Field E) (j : Lift (s.v q l) E),
      ∀ i : Quad, Joint j q s.z s.w (s.X i.1 i.2) (menu (B.factorization q))
        (FeeBridge.perUnit u (s.raw i) q l)) ∧
  (∀ i, Tail.Local s.p s.v s.z s.w (s.X i.1 i.2) u (s.raw i)) ∧
  (∀ i, Tail.Irrational s.z (s.X i.1 i.2) →
    FeeBridge.AllPrimes s.p u (s.raw i) (s.arch i-Tail.sumAll s.p (s.row i)))

theorem system (h : ATG.Geometric) (t : ℤ) :
    ∃ (L : Subfield ℂ) (s : System L t B N), Spectra s := by
  let L := Roots.subfield ((t:ℚ)/N)
  let r := Roots.canonical ((t:ℚ)/N)
  let s := Finite.places L B N
  let X := fun i : Quad => r.X i.1 i.2
  let M := fun q => menu (B.factorization q)
  obtain ⟨T,hl,hs⟩ := h L
  obtain ⟨raw,sel⟩ := select s r.z (r.z^2) X M r.pair (fun q => finiteMenu _)
    (localData B N X M hl) (compare B N X M r.hz (hs.globalLaw hl))
  let a : System L t B N := ⟨r.z,r.z^2,r.pair,r.X,r.W,r.split,r.paired,s.p,s.v,
    s.normalized,s.positive,s.embeddings,s.emb,s.weight,s.nonneg,s.mass,raw⟩
  exact ⟨L,a,sel.onSupport,sel.offSupport,sel.spectral⟩

theorem Spectra.restricted {L : Type} [Field L] [CharZero L] {a B N : ℕ} {t : ℤ}
    {s : System L t B N} (h : Spectra s) (hp : Primitive (a^2) B N)
    (ht : t.natAbs=B) (he : ((N:ℤ)-t).natAbs=a^2) (hall : Refined.All24 t N) :
    ∀ i, FeeBridge.RawAt s.p u (s.raw i) (s.arch i-total s.p (s.row i)) := by
  have ha : 0<a := Nat.pos_of_ne_zero (fun e => by have hh := hp.1; simp [e] at hh)
  intro i
  exact Tail.truncate match_u s.pair supported s.positive
    (Infinity24.filled hp.2.1 hp.2.2.1 ha ht he s.roots s.normalized i)
    (h.2.1 i) (h.2.2 i (Infinity24.irrational s.pair s.roots hall i))

end FC.Thirteen
#print axioms FC.Thirteen.system
#print axioms FC.Thirteen.Spectra.restricted
