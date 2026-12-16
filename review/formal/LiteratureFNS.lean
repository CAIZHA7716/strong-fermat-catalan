import TraceModels
import LiteratureSigns

/-! The external modular implication is stated in terms of counts
on the actual curves. The conversion to arrays, signs, natural
residues and the single index for every prime is a theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Papers
open Trace CRT

def reference : List Model :=
  [⟨0,0,1,0,-7⟩,⟨1,-1,0,12,8⟩,⟨0,1,0,-2,0⟩,⟨0,0,0,3,0⟩,
    ⟨0,0,0,-3,6⟩,⟨0,0,0,-24,48⟩,⟨0,0,0,24,-16⟩]

def twistSet : List ℤ := [1,-1,2,-2,3,-3,6,-6]

def Frobenius (p a : ℕ) (b c : ℤ) :=
  ∃ E∈reference, ∃ d∈twistSet, ∀ (q : ℕ) [Fact q.Prime],
    5≤q → q≠p → (¬(q:ℤ)∣c) →
      (frey a b).trace q ≡ E.trace q * legendreSym q d [ZMOD (p:ℤ)]

def FNSCounts : Prop :=
  ∀ (p a : ℕ) (b c : ℤ), 17≤p → p.Prime → signed p a b c → 2≤c.natAbs →
    Frobenius p a b c

theorem model_index {E : Model} (he : E∈reference) : ∃ j<7, model j=E := by
  have hs : (List.range 7).map model=reference := rfl
  rw [← hs] at he
  obtain ⟨j,hj,he⟩ := List.mem_map.mp he
  exact ⟨j,List.mem_range.mp hj,he⟩

theorem twist_index {d : ℤ} (hd : d∈twistSet) {j : ℕ} (hj : j<7) :
    ∃ i<56, i/8=j ∧ twist i=d := by
    have hs : (List.range 8).map twist=twistSet := rfl
    rw [← hs] at hd
    obtain ⟨k,hk,he⟩ := List.mem_map.mp hd
    have hh := List.mem_range.mp hk
    refine ⟨8*j+k,by omega,by omega,?_⟩
    unfold twist at *
    rw [show (8*j+k)%8=k%8 by omega,he]

theorem Frobenius.index {p a : ℕ} {b c : ℤ} (h : Frobenius p a b c) :
    ∃ i<56, Matches p a b c i := by
  obtain ⟨E,he,d,hd,hf⟩ := h
  obtain ⟨j,hj,hE⟩ := model_index he
  obtain ⟨i,hi,hi',hd'⟩ := twist_index hd hj
  refine ⟨i,hi,?_⟩
  intro q hq h5 hqp hnc
  let _ : Fact q.Prime := ⟨hq⟩
  have hn : ¬(q:ℤ)∣c := fun h => hnc (by simp [res,Int.emod_eq_zero_of_dvd h])
  rw [frey_exact h5,ref_exact h5,hi',hE,hd']
  exact congrArg Int.toNat (hf q h5 hqp hn)

theorem FNSCounts.read (h : FNSCounts) : Trace.FNS := by
  intro p a b c h17 hp ha hb hc hg he
  exact (h _ _ _ _ h17 hp ⟨ha,hb,by omega,hg,he⟩ hc).index

end FC.Papers
#print axioms FC.Papers.Frobenius.index
#print axioms FC.Papers.FNSCounts.read
