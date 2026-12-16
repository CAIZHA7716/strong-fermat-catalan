import Traces
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! The array character and the modular indexing used by the sieve
represent exactly the quadratic character of the finite field. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Trace
open CRT

variable {q r : ℕ} [Fact q.Prime]

theorem res_val (x : ℤ) : res x q = (x : ZMod q).val := by
  rw [res,← ZMod.val_intCast,Int.toNat_natCast]

theorem res_cast (x : ℤ) : (res x q : ZMod q)=(x:ZMod q) := by
  rw [res_val,ZMod.natCast_zmod_val]

theorem square_iff (hr : r<q) :
    ((List.range q).any (fun x => decide (x*x%q=r)))=true ↔ IsSquare (r:ZMod q) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x,_,hd⟩
    have hx := of_decide_eq_true hd
    refine ⟨(x:ZMod q),?_⟩
    rw [← hx,ZMod.natCast_mod,Nat.cast_mul]
  · rintro ⟨x,hx⟩
    exact ⟨x.val,List.mem_range.mpr x.val_lt,decide_eq_true (by
      rw [← ZMod.val_mul,← hx,ZMod.val_natCast,Nat.mod_eq_of_lt hr])⟩

theorem char_eq (hr : r<q) : character q r=quadraticChar (ZMod q) (r:ZMod q) := by
  by_cases hz : r=0
  · simp [character,hz]
  have h₀ : ((r:ℤ):ZMod q)≠0 := by
    rw [Int.cast_natCast]
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hr,ZMod.val_zero] at hv
    exact hz hv
  rw [character,ite_eq_right hz]
  split
  · next hs =>
      have h := (legendreSym.eq_one_iff q h₀).mpr (by simpa using (square_iff hr).mp hs)
      simpa only [legendreSym,Int.cast_natCast] using h.symm
  · next hs => exact (quadraticChar_neg_one_iff_not_isSquare.mpr (mt (square_iff hr).mpr hs)).symm

theorem ch_mod (t : ℕ) :
    ch (characters q) (t%q)=quadraticChar (ZMod q) (t:ZMod q) := by
  have h := Nat.mod_lt t (@Fact.out q.Prime).pos
  rw [ch_correct h,char_eq h,ZMod.natCast_mod]

theorem ch_int (x : ℤ) : ch (characters q) (res x q)=legendreSym q x := by
  have h := res_lt x (@Fact.out q.Prime).pos
  rw [ch_correct h,char_eq h,res_cast,legendreSym]

theorem sum_residues (g : ZMod q → ℤ) (f : ℕ → ℤ)
    (he : ∀ x<q, f x=g x) : ((List.range q).map f).sum = ∑ x, g x := by
  rw [← List.sum_toFinset f List.nodup_range,List.toFinset_range]
  apply Finset.sum_bij (fun (x : ℕ) _ => (x:ZMod q))
  · exact fun _ _ => Finset.mem_univ _
  · intro a ha b hb h
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp ha),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] using hv
  · intro b _
    exact ⟨b.val,Finset.mem_range.mpr b.val_lt,ZMod.natCast_zmod_val b⟩
  · exact fun x h => he x (Finset.mem_range.mp h)

end FC.Trace
#print axioms FC.Trace.char_eq
#print axioms FC.Trace.sum_residues
