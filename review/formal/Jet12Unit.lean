import Jet12Pole

/-! At 2 the unmeasured operand is even when both measured orders
vanish. A square gives cost 1 and a possibly doubled square costs at
most 3/2. The relation between the two radicals is exact. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Fibre.Project12
open Jet Infinity12

variable {A B C q c : ℕ} {u : ℚ} {t : ℝ}

theorem even_left (hp : Primitive A B C)
    (hB : B.factorization 2=0) (hC : C.factorization 2=0) :
    1≤A.factorization 2 := by
  have hb := odd_order hB hp.2.1
  have hc := odd_order hC hp.2.2.1
  have he := hp.2.2.2.2.2.2
  exact Nat.prime_two.factorization_pos_of_dvd hp.1.ne' (by omega)

def quiet (q c : ℕ) (t : ℝ) := if q=2 ∧ c=0 then t else loss q c

theorem quiet_pos (q c : ℕ) (ht : 1≤t) : 0≤quiet q c t := by
  unfold quiet;split
  · linarith
  exact loss_nonneg _ _

variable {K E : Type} [Field K] [Field E] [CharZero K] {v : Val K} {x z w : K}

theorem unit_two (j : Lift v E) (nv : Normal v 2) (pair : Eisen z w)
    (hp : Primitive A B C) (hr : Ratio12 A B C u)
    (hB : B.factorization 2=0) (hC : C.factorization 2=0)
    (ht : 1≤t) (hd : 2-(A.factorization 2:ℝ)/2≤t)
    (hf : root (u:K) x) : InChart j z w x t := by
  have s : Scale v 1 0 := normal_at nv
  have hh := j_order nv hp.1 hp.2.2.1 hr.2
  rw [Rat.cast_add,Rat.cast_one,hC,Nat.cast_zero,sub_zero,← half_sq hf] at hh
  have hs := hh.root (by decide)
  rw [Nat.cast_ofNat] at hs
  have hn : 0<(A.factorization 2:ℝ)/2 := by
    have H : 1≤(A.factorization 2:ℝ) := by exact_mod_cast even_left hp hB hC
    linarith
  have hl := rational_square j nv Nat.prime_two hp.1 hp.2.2.1 hr.2
    (Or.inr hC) rfl (show half x ^ 2=((u+1:ℚ):K) by rw [Rat.cast_add,Rat.cast_one,half_sq hf])
  have hK := (rootCost_bounds 2 (A.factorization 2+C.factorization 2)).2
  have hS := hl.reg hs hn.le (show -t≤_ by linarith)
  have h := j_order nv hp.2.1 hp.2.2.1 hr.1
  rw [hB,hC,Nat.cast_zero,sub_zero,← rad_sq hf] at h
  have hu := h.unit_root (by decide)
  have hL := rational_square j nv Nat.prime_two hp.2.1 hp.2.2.1 hr.1
    (Or.inl hB) (by rw [hB,hC] : B.factorization 2+C.factorization 2=0) (rad_sq hf)
  have hR := hL.reg hu le_rfl (show -t≤_ by norm_num [rootCost];linarith)
  have hT := hS.add hR (by linarith)
  have hU := hu.add_ge hs.ge hn
  rw [add_comm,split_cube (root_ne hf)] at hU
  rw [split_cube (root_ne hf)] at hT
  exact chart_unit s pair (hU.unit_root (by decide)).ge
    (hT.2.pull_unit hU (by simpa using s.three) (by decide) (by linarith)) (by linarith)

theorem passive (j : Lift v E) (nv : Normal v q) (hq : q.Prime) (pair : Eisen z w)
    (hp : Primitive A B C) (hr : Ratio12 A B C u) (hA : NoOddSimple A)
    (hB : B.factorization q=0) (hC : C.factorization q=0 ∨ 4≤C.factorization q)
    (ht : 1≤t) (hd : q=2 → C.factorization q=0 → 2-(A.factorization 2:ℝ)/2≤t)
    (hf : root (u:K) x) : InChart j z w x (quiet q (C.factorization q) t) := by
  rcases hC with hc|hc
  · by_cases hq' : q=2
    · subst q
      rw [quiet,ite_eq_left ⟨rfl,hc⟩]
      exact unit_two j nv pair hp hr hB hc ht (hd rfl hc) hf
    have h := odd_chart j nv hq hq' hp (hA _ hq') hB hc hr hf pair
    simpa [quiet,loss,hq',hc,Local12.h₃] using h
  rw [quiet,ite_eq_right (show ¬(q=2 ∧ C.factorization q=0) by omega)]
  exact pole j nv hq pair hp.2.1 hp.2.2.1 hr.1 hB hc hf

end FC.Fibre.Project12
#print axioms FC.Fibre.Project12.unit_two
#print axioms FC.Fibre.Project12.passive
