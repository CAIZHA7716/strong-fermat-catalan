import Finite

/-! A one-sided exact integer test. Out of fuel always fails on a nonempty interval. -/
set_option autoImplicit false
namespace FC

def avoids (f : ℕ → ℕ) (t a b : ℕ) : ℕ → Bool
  | 0 => decide (b ≤ a)
  | fuel+1 =>
    if b ≤ a then true else
      let m := (a+b)/2
      let r := f m
      if r < t then avoids f t (m+1) b fuel
      else if t < r then avoids f t a m fuel
      else false

theorem avoids_sound {f : ℕ → ℕ} {t a b fuel z : ℕ} (hf : Monotone f)
    (hl : a ≤ z) (hr : z < b) (ht : f z = t)
    (h : avoids f t a b fuel = true) : False := by
  induction fuel generalizing a b with
  | zero =>
    simp only [avoids,decide_eq_true_eq] at h
    omega
  | succ fuel ih =>
    have hne : ¬ b ≤ a := by omega
    simp only [avoids,hne,ite_false] at h
    split at h
    · next hs =>
        have le : (a+b)/2 < z := by
          by_contra! h'
          have := hf h'
          omega
        exact ih (Nat.succ_le_iff.mpr le) hr h
    · split at h
      · next hs =>
          have le : z < (a+b)/2 := by
            by_contra! h'
            have := hf h'
            omega
          exact ih hl le h
      · contradiction

end FC
#print axioms FC.avoids_sound
