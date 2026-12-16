import ATGMarkPower

/-! In degree one the monomial indexed by 1 is the first row. The chosen order of rank-two tests is increasing in the slot, then in its layer. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet

variable {A L E : Type} [CommRing A] [CommRing L] [Field E] {v : Val E}
variable {N : ℕ}

theorem output_one (p : Place A L v) (T : Two L) (u : Vec 1 A) :
    output p T (1 : Ix 1) u=T 0 0*p.σ (u 1)+T 0 1*p.σ (u 0) := by
  rw [output,Matrix.mulVec,dotProduct]
  erw [Fin.sum_univ_two]
  simp [ρ,row,lin,add_comm]

theorem degree_one (p : Place A L v) (T : Two L) (k : ℕ) (d : ℝ) :
    degree 1 p T k 0 d 1 =
      [⟨p,output p T (1 : Ix 1),k,d⟩] := by
  simp [degree,rows,List.range_succ,idx,request]

def seq (a : Ix N → ℕ) : ℕ → List (Ix N)
  | 0 => []
  | k+1 => List.replicate (a (idx N k)) (idx N k) ++ seq a k

def previous (a : Ix N → ℕ) (k : ℕ) (i : Ix N) := if i.val<k then a i else 0

theorem idx_of_lt {k : ℕ} (h : k<N+1) : idx N k=⟨k,h⟩ := by simp [idx,h]

theorem seq_count (a : Ix N → ℕ) {k : ℕ} (hk : k≤N+1) :
    orders (seq a k) = previous a k := by
  induction k with
  | zero => funext i;simp [seq,orders,previous]
  | succ k ih =>
    funext i
    have he : k<N+1 := hk
    rw [seq,orders_replicate,ih (by omega),idx_of_lt he]
    simp only [previous]
    by_cases h : i.val=k
    · have hh : i=⟨k,he⟩ := Fin.ext h
      subst i
      simp
    have hn : i≠⟨k,he⟩ := fun he => h (congrArg Fin.val he)
    simp [hn,show i.val<k+1 ↔ i.val<k by omega]

theorem seq_full (a : Ix N → ℕ) : orders (seq a (N+1))=a := by
  rw [seq_count a le_rfl]
  funext i
  rw [previous,ite_eq_left i.isLt]

def current (a : Ix N → ℕ) (i : Ix N) (j : ℕ) (r : Ix N) :=
  previous a i.val r + if r=i then j else 0

theorem inc_current (a : Ix N → ℕ) (i : Ix N) (j : ℕ) :
    current a i (j+1)=bump (current a i j) i := by
  funext r
  simp only [bump,current]
  split <;> omega

theorem now (a : Ix N → ℕ) (i : Ix N) (j : ℕ) :
    current a i j i=j := by simp [current,previous]
theorem start (a : Ix N → ℕ) (i : Ix N) :
    current a i 0=previous a i.val := by funext r;simp [current]
theorem finish (a : Ix N → ℕ) (i : Ix N) :
    current a i (a i)=previous a (i.val+1) := by
  have hi := seq_count a (show i.val+1≤N+1 from i.isLt)
  funext r
  rw [←hi,seq,orders_replicate,seq_count a (Nat.le_of_lt i.isLt),idx_of_lt i.isLt]
  rfl

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.output_one
#print axioms FC.Fibre.ATG.H.Power.degree_one
#print axioms FC.Fibre.ATG.H.Power.seq_full
