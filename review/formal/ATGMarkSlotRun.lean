import ATGMarkSlot

/-! Identify the rank-two volume with its nested sequence of minima. Domain includes exactly the conditions at earlier slots and the lower layers at the same slot. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Finset

namespace System
variable {A L E : Type} [CommRing A] [CommRing L] [Field E] {v : Val E}
variable {N : ℕ} (s : System A L v (Ix N)) (a : Ix N → ℕ)

def rankRequest (i : Ix N) (j : ℕ) : Request A L v (Vec 1 A) :=
  ⟨s.p i,output (s.p i) (s.T i) (1 : Ix 1),j,s.q.d i⟩

def domain (a : Ix N → ℕ) := {u : Vec 1 A |
    ∀ i,(s.p i).π^(a i)∣output (s.p i) (s.T i) (1 : Ix 1) u}

def localValues (i : Ix N) (j : ℕ) :=
  (s.rankRequest i j).values (s.domain (current a i j))

theorem cut_at (i : Ix N) (j : ℕ) :
    (s.rankRequest i j).cut (s.domain (current a i j)) =
       s.domain (current a i (j+1)) := by
  ext u
  change ((∀ r,(s.p r).π^(current a i j r)∣output (s.p r) (s.T r) (1 : Ix 1) u) ∧
      (s.p i).π^(j+1)∣output (s.p i) (s.T i) (1 : Ix 1) u) ↔ _
  constructor
  · rintro ⟨hu,ht⟩ r
    by_cases he : r=i
    · subst r
      rw [now]
      exact ht
    simpa only [current,he,ite_false] using hu r
  intro hu
  refine ⟨?_,by simpa only [now] using hu i⟩
  intro r
  by_cases he : r=i
  · subst r
    rw [now]
    have ht := hu i
    rw [now] at ht
    exact (pow_dvd_pow _ (Nat.le_succ j)).trans ht
  simpa only [current,he,ite_false] using hu r

theorem closed_values (i : Ix N) (j : ℕ) (x : ℝ) :
    x∈s.localValues a i j ↔
      ∃ u : Vec 1 A, (∀ r : Ix N,r.val< i.val →
        (s.p r).π^(a r) ∣ output (s.p r) (s.T r) (1 : Ix 1) u) ∧
        ∃ y, (s.p i).Read j (output (s.p i) (s.T i) (1 : Ix 1) u) y ∧ Eqv v y x := by
  constructor
  · rintro ⟨u,hu,hy⟩
    refine ⟨u,?_,hy⟩
    intro r hr
    have hne : r≠i := fun h => (ne_of_lt hr) (congrArg Fin.val h)
    simpa only [current,previous,hr,hne,ite_true,ite_false,add_zero] using hu r
  rintro ⟨u,hu,y,hy,hx⟩
  refine ⟨u,?_,y,hy,hx⟩
  intro r
  by_cases h : r=i
  · subst r
    rw [now]
    obtain ⟨c,hc,_⟩ := hy
    exact ⟨c,hc⟩
  by_cases hr : r.val< i.val
  · simpa [current,previous,hr,h] using hu r hr
  simp [current,previous,hr,h]

variable (cost : Ix N → ℕ → ℝ)
def billTo (k : ℕ) := ∑ r∈range k, s.q.d (idx N r)*∑ j∈range (a (idx N r)),cost (idx N r) j

def Charges := ∀ i : Ix N, ∀ j<a i, IsLeast (s.localValues a i j) (cost i j)

theorem step_append (hc : s.Charges a cost) (i : Ix N) {j : ℕ} (hj : j≤a i)
    (h : Runs Set.univ (s.initialProgram 1 (seq a i.val)) (s.domain (previous a i.val))
      (s.billTo a cost i.val)) :
    Runs Set.univ (s.initialProgram 1 (List.replicate j i ++ seq a i.val))
      (s.domain (current a i j)) (s.billTo a cost i.val+s.q.d i*∑ r∈range j,cost i r) := by
  induction j with
  | zero => simpa [start]
  | succ j ih =>
    have he := ih (by omega)
    have hh : Runs (s.domain (current a i j)) [s.rankRequest i j]
        (s.domain (current a i (j+1))) (s.q.d i*cost i j) := by
      rw [←add_zero (s.q.d i*cost i j)]
      exact Runs.cons (hc i j hj) (by rw [s.cut_at];exact Runs.nil _)
    have hu : orders (List.replicate j i ++ seq a i.val) i=j := by
      rw [orders_replicate,seq_count a (Nat.le_of_lt i.isLt)]
      simp [previous]
    rw [List.replicate_succ,List.cons_append,initialProgram,hu,degree_one,
      sum_range_succ,mul_add,←add_assoc]
    exact he.append hh

theorem run_prefix (hc : s.Charges a cost) {k : ℕ} (hk : k≤N+1) :
    Runs Set.univ (s.initialProgram 1 (seq a k)) (s.domain (previous a k))
      (s.billTo a cost k) := by
  induction k with
  | zero =>
    have hh : s.domain (previous a 0)=Set.univ := by
      ext u
      simp [domain,previous]
    rw [hh,seq,initialProgram,billTo,range_zero,sum_empty]
    exact Runs.nil _
  | succ k ih =>
    have he : k<N+1 := hk
    have hh := s.step_append a cost hc ⟨k,he⟩ le_rfl (ih (by omega))
    rw [finish] at hh
    rw [seq,billTo,sum_range_succ,idx_of_lt he]
    exact hh

theorem base_eval (hc : s.Charges a cost) :
    s.baseVolume (seq a (N+1)) =
      ∑ i,s.q.d i*∑ j∈range (a i),cost i j := by
  rw [baseVolume,(s.run_prefix a cost hc le_rfl).volume_eq,billTo,
    ←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [idx_of_lt i.isLt]

end System

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.System.closed_values
#print axioms FC.Fibre.ATG.H.Power.System.base_eval
