import SignedKernel
import Candidates
import Mathlib.Data.Set.Finite.Lattice

namespace SFC3.Kernel

variable {N a b : ℤ}

/-- The list is chosen before a,b. It depends on N only through its signed kernel. -/
theorem cover12 (hn : N ≠ 0) (hf : Full12 N) :
    ∃ (D : ℤ) (d u m : ℕ), Decomposition N D d u m ∧
      ∃ L : Finset (Cubic ℤ), (∀ G, G ∈ L ↔ Candidate D G) ∧
        ∀ a b : ℤ, Int.gcd b N = 1 → a^2+b^3 = N →
          ∃ G ∈ L, Representative a b D (m : ℤ) G := by
  obtain ⟨D,d,u,m,h⟩ := decompose hn hf
  obtain ⟨L,hL,cov⟩ := SFC3.finite_cover D h.nonzero
  refine ⟨D,d,u,m,h,L,hL,?_⟩
  intro a b cop e
  exact cov a b m (by exact_mod_cast h.m_pos) (e.trans h.eq.symm) (h.coprime cop)

theorem representative12 (hn : N ≠ 0) (cop : Int.gcd b N = 1)
    (e : a^2+b^3 = N) (hf : Full12 N) :
    ∃ (D : ℤ) (d u m : ℕ), Decomposition N D d u m ∧
      ∃ L : Finset (Cubic ℤ), (∀ G, G ∈ L ↔ Candidate D G) ∧
        ∃ G ∈ L, Representative a b D (m : ℤ) G := by
  obtain ⟨D,d,u,m,h,L,hL,cov⟩ := cover12 hn hf
  exact ⟨D,d,u,m,h,L,hL,cov a b cop e⟩

def Allowed (D : ℤ) : Prop := D ≠ 0 ∧ D.natAbs ≤ 138250 ∧ Squarefree D.natAbs

theorem finite_allowed : {D | Allowed D}.Finite := by
  apply (Set.finite_Icc (-138250 : ℤ) 138250).subset
  intro D h
  have hD : Allowed D := h
  have := hD.2.1
  exact ⟨by omega, by omega⟩

/-- One finite list for the entire strict height range, with both signs included. -/
theorem uniform_cover12 :
    ∃ L : Finset (Cubic ℤ),
      (∀ G, G ∈ L ↔ ∃ D, Allowed D ∧ Candidate D G) ∧
      ∀ a b N : ℤ, N ≠ 0 → Int.gcd b N = 1 → a^2+b^3 = N →
        Full12 N → N.natAbs < 2^222 →
          ∃ (D : ℤ) (d u m : ℕ), Decomposition N D d u m ∧ Allowed D ∧
            ∃ G ∈ L, Representative a b D (m : ℤ) G := by
  classical
  have fin := finite_allowed.biUnion (t := fun D => {G | Candidate D G})
    (fun D _ => finite_candidates D)
  have mem (G) : G ∈ fin.toFinset ↔ ∃ D, Allowed D ∧ Candidate D G := by
    simp only [fin.mem_toFinset,Set.mem_iUnion,Set.mem_ofPred_eq,exists_prop]
  refine ⟨fin.toFinset,mem,?_⟩
  intro a b N hn cop e hf lt
  obtain ⟨D,d,u,m,h,_,_,G,_,rep⟩ := representative12 hn cop e hf
  have ok : Allowed D := ⟨h.nonzero,h.bound lt,h.abs_eq.symm ▸ h.split.sqfree⟩
  exact ⟨D,d,u,m,h,ok,G,(mem G).mpr ⟨D,ok,rep.candidate⟩,rep⟩

end SFC3.Kernel
