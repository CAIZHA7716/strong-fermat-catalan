import ATGMarkCopies

/-! Simultaneous layers have the full lattice as their image. Their successive pivots are computed on the actual joint kernel, then summed over the entire list of runs. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Matrix Finset

namespace Joint
variable {E : Type} [Field E] {e : ℕ} {v : Val E}
variable {A L : Type} [CommRing A] [CommRing L] {x a : ℝ}
variable {W : Type} [SMul A W]
    {t : Request A L v W} {S : Set W}

namespace Change
variable (b : Change A L v e x)

theorem jointPivots (hs : Stable A S) (ht : Homog t) (h : IsLeast (t.values S) a) :
    Pivots v (b.jointImage t (copies e S)) (e*a+different t.k x) := by
  obtain ⟨r,ha,hr⟩ := layer_eq hs ht h
  have hi : b.jointImage t (copies e S) =
      image v (b.mapAt t.p t.k*diagonal (fun _ => r)) := by
    ext y
    constructor
    · rintro ⟨z,hz,u,hu,rfl⟩
      have hh (i : Fin e) : ∃ c,Ge v c 0 ∧ r*c=u i := by
        have hmem : u i ∈ layer t S := ⟨_,hz i,hu i⟩
        rw [hr] at hmem
        exact hmem
      choose c hc he using hh
      refine ⟨c,hc,?_⟩
      have hm : diagonal (fun _ : Fin e => r)*ᵥc=u := by
        ext i
        rw [mulVec_diagonal]
        exact he i
      rw [←mulVec_mulVec,hm]
    rintro ⟨c,hc,rfl⟩
    have hh (i : Fin e) : ∃ z∈S,t.p.Read t.k (t.f z) (r*c i) := by
      change r*c i∈layer t S
      rw [hr]
      exact ⟨_,hc i,rfl⟩
    choose z hz he using hh
    refine ⟨z,hz,fun i => r*c i,he,?_⟩
    rw [←mulVec_mulVec]
    congr 1
    ext i
    rw [mulVec_diagonal]
  rw [hi]
  exact pivots (b.scaled t.p t.k ha)
end Change

namespace Change
variable (b : Change A L v e x)

def first (t : Request A L v W) (U : Set (Fin e → W)) :=
  sInf {a : ℝ | Pivots v (b.jointImage t U) a}

def total (U : Set (Fin e → W)) : List (Request A L v W) → ℝ
  | [] => 0
  | t::l => t.d*b.first t U + total (b.cut t U) l

def correction (l : List (Request A L v W)) (x : ℝ) :=
  (l.map fun t => t.d*different t.k x).sum

theorem first_eq (hs : Stable A S) (ht : Homog t) (h : IsLeast (t.values S) a) :
    b.first t (copies e S)=e*a+different t.k x := by
  have hi := b.jointPivots hs ht h
  have he : {a : ℝ | Pivots v (b.jointImage t (copies e S)) a}={e*a+different t.k x} := by
    ext y
    exact ⟨fun hy => Pivots.unique hy hi,fun hy => (show y=e*a+different t.k x from hy).symm ▸ hi⟩
  rw [first,he,csInf_singleton]

theorem total_eq [IsDomain L] {l : List (Request A L v W)} {U : Set W} (h : Runs S l U a)
    (hs : Stable A S) (hl : ∀ t∈l,Homog t) :
    b.total (copies e S) l=e*a+correction l x := by
  induction h with
  | nil => simp [total,correction]
  | @cons S U t l a y h _ ih =>
    have ht := hl t List.mem_cons_self
    rw [total,b.first_eq hs ht h,b.cut_eq,ih (cut_stable hs ht)
      (fun s hs => hl s (List.mem_cons_of_mem _ hs))]
    simp only [correction,List.map_cons,List.sum_cons]
    ring
end Change

end Joint

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Joint.Change.jointPivots
#print axioms FC.Fibre.ATG.H.Power.Joint.Change.total_eq
