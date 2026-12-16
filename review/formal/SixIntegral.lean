import Offers

/-! Recover the six-point estimate from per-mark integrals in both base cases.
The actual active branch has contact m/2, m/2+1, or (m-3)/2 at the three
types of places. The height comparison has no dyadic credit left to take. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace FC.Fibre
open Real Refined Gain Local6

def row6 (k q : ℕ) : Row :=
  if k=17 then
    if q=2 then ⟨19/2,15/2,6.335⟩
    else if q=3 then ⟨7,6,4.726⟩
    else ⟨17/2,15/2,5.758⟩
  else
    if q=2 then ⟨15/2,11/2,4.931⟩
    else if q=3 then ⟨5,4,3.342⟩
    else ⟨13/2,11/2,4.381⟩

def step6 : Row := ⟨1/2,1/2,0.341⟩

def ask6 (k q m _b : ℕ) (_i : Fin 6) :=
  if m=0 then (if q=3 then -(1/4) else 0)
  else (row6 k q).read step6 f2 (3/4) ((m:ℝ)-k) + (if q=3 then 1/2 else 0)

theorem row6_ok (k q : ℕ) : (row6 k q).ok := by
  unfold row6
  split_ifs <;> decide +kernel

theorem row6_eq (k q : ℕ) :
    start k q = value ((row6 k q).term f2 (3/4)) + (if q=3 then 1/2 else 0) := by
  unfold start row6
  split_ifs <;> first | omega | rfl | exact (add_zero _).symm

theorem ask6_bound {k q m b : ℕ} (hm : m=0 ∨ k≤m) (i : Fin 6) :
    localGain k q m ≤ ask6 k q m b i := by
  unfold localGain ask6
  split
  · exact le_rfl
  next he =>
    have hk : (k:ℝ) ≤ m := by exact_mod_cast hm.resolve_left he
    have h := Row.bound (row6_ok k q) (b:=step6) (P:=f2) (flag:=3/4)
      (by decide +kernel) (by norm_num [Admissible,f2]) (by decide +kernel) (by norm_num)
      (sub_nonneg.mpr hk)
    rw [row6_eq,add_right_comm]
    exact add_le_add_left h _

def arch6 (A B C : ℕ) (z : ℝ) := ht A B C/6 + log z/2 + log 3/4

def Six (k A B C : ℕ) :=
  ∃ x z, Local6.Surface A B C x z ∧ Realized C B (arch6 A B C z) (Fees.fee Fees.F2) (ask6 k)

theorem read6 {k n A B c : ℕ} (hkn : k≤n) (h : Six k A B (c^n)) :
    D6 k A B (c^n) := by
  obtain ⟨x,z,hs,h⟩ := h
  refine ⟨x,z,hs,assemble h ?_⟩
  intro q _
  have ht := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => ask6_bound (q:=q) (b:=B.factorization q) (order_ge hkn c q) i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  exact ht

end FC.Fibre
#print axioms FC.Fibre.read6
