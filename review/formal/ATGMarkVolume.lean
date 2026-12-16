import ATGMarkLedger

/-! The finite local version of H's symmetric-power volume lemma. Input is a list of rank-two requests and a list of common layers, each in reverse chronological order. Both volumes are taken on actual columns. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet

variable {A L E I W : Type} [CommRing A] [CommRing L] [Field E] {v : Val E}

def volume (l : List (Request A L v W)) :=
  sInf {x : ℝ | ∃ U, Runs Set.univ l U x}

theorem Runs.volume_eq {l : List (Request A L v W)} {U : Set W} {x : ℝ}
    (h : Runs Set.univ l U x) : volume l=x := by
  have hh : {y : ℝ | ∃ V, Runs Set.univ l V y}={x} := by
    ext y
    constructor
    · rintro ⟨_,hy⟩
      exact (hy.unique h).2
    rintro (rfl : y=x)
    exact ⟨_,h⟩
  rw [volume,hh,csInf_singleton]

variable [DecidableEq I]
def orders : List I → I → ℕ
  | [] => fun _ => 0
  | i::l => bump (orders l) i

theorem orders_replicate (i : I) (n : ℕ) (l : List I) (j : I) :
    orders (List.replicate n i ++ l) j=orders l j+if j=i then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,orders,bump,ih]
    split <;> omega

theorem orders_exists [Fintype I] (a : I → ℕ) : ∃ l : List I, orders l=a := by
  have he (s : Finset I) : ∃ l : List I, ∀ j, orders l j = if j∈s then a j else 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[],by simp [orders]⟩
    | insert i s hi ih =>
      obtain ⟨l,hl⟩ := ih
      refine ⟨List.replicate (a i) i ++ l,?_⟩
      intro j
      rw [orders_replicate,hl]
      simp only [Finset.mem_insert]
      by_cases h : j=i
      · subst j; simp [hi]
      simp [h]
  obtain ⟨l,hl⟩ := he Finset.univ
  exact ⟨l,by funext j; simpa using hl j⟩

namespace System
variable (s : System A L v I)

def initialProgram (n : ℕ) : List I → Program A L v n
  | [] => []
  | i::l => initialProgram n l ++ degree n (s.p i) (s.T i) (orders l i) 0 (s.q.d i) n

def allProgram (n : ℕ) (l : List I) : List I → Program A L v n
  | [] => s.initialProgram n l
  | i::u => allProgram n l u ++ rows n (s.p i) (s.T i) (orders l i) (orders u i) (s.q.d i) 0 0

variable [Fintype I] [IsDomain L]

theorem initialProgram_valid (n : ℕ) (l : List I) :
    s.Valid n (orders l) (fun _ => 0) (s.initialProgram 1 l) (s.initialProgram n l) := by
  induction l with
  | nil => exact s.initial_valid n
  | cons i l ih => exact ih.add i

theorem allProgram_valid (n : ℕ) (l u : List I) :
    s.Valid n (orders l) (orders u) (s.initialProgram 1 l) (s.allProgram n l u) := by
  induction u with
  | nil => exact s.initialProgram_valid n l
  | cons i u ih => exact ih.raise i

theorem sym (n : ℕ) (l u : List I) :
    volume (s.allProgram n l u) =
       Sym.J n*(volume (s.initialProgram 1 l)-s.q.scalar (castOrd (orders l))/2)+
         Sym.rank n*s.q.scalar (mean n (orders l) (orders u)) := by
  obtain ⟨B,ω,V,hs,h₁,h₂⟩ := s.allProgram_valid n l u
  rw [h₁.volume_eq,h₂.volume_eq,expected]

end System

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.System.allProgram_valid
#print axioms FC.Fibre.ATG.H.Power.System.sym
