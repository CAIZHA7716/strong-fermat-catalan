import Directions

namespace SFC3.Lift

variable {G : Cubic ℤ} {p e k : ℕ} {t₀ x y v : ℤ}

theorem run_bounds (hp : p.Prime) (hr : 0 ≤ t₀ ∧ t₀ < p) (n : ℕ) :
    0 ≤ run G p t₀ v n ∧ run G p t₀ v n < (p:ℤ)^(n+1) := by
  induction n with
  | zero => simpa [run] using hr
  | succ n ih =>
    let M := (p:ℤ)^(n+1)
    let t := run G p t₀ v n
    let z := digit p (F G t / (g p*M)) v
    have hz : 0 ≤ z ∧ z < p := digit_bounds hp _ _
    have hm : 0 ≤ M := pow_nonneg (Int.natCast_nonneg p) _
    change 0 ≤ t + M*z ∧ t + M*z < (p:ℤ)^(n+1+1)
    rw [pow_succ]
    refine ⟨add_nonneg ih.1 (mul_nonneg hm hz.1),?_⟩
    calc
      t + M*z < M + M*z := add_lt_add_left ih.2 _
      _ = M*(z+1) := by ring
      _ ≤ M*p := mul_le_mul_of_nonneg_left (by omega) hm

def depth (p e : ℕ) := if p = 3 then e-1 else e
def modulus (p e : ℕ) := (p:ℤ)^e / g p

theorem depth_spec (he : 1 ≤ e) (h3 : p = 3 → 2 ≤ e) :
    1 ≤ depth p e ∧ g p * (p:ℤ)^depth p e = (p:ℤ)^e ∧
      modulus p e = (p:ℤ)^depth p e := by
  have pos : 1 ≤ depth p e := by unfold depth; split <;> omega
  have eq : g p * (p:ℤ)^depth p e = (p:ℤ)^e := by
    by_cases h : p = 3
    · subst p
      rw [g,depth,ite_eq_left rfl,ite_eq_left rfl]
      norm_num
      exact (pow_succ' (3:ℤ) (e-1)).symm.trans (by rw [Nat.sub_add_cancel he])
    · simp [depth,g,h]
  refine ⟨pos,eq,?_⟩
  unfold modulus
  rw [← eq,Int.mul_ediv_cancel_left _ (g_pos p).ne']

theorem Local.output (hp : p.Prime) (he : 1 ≤ e) (h3 : p = 3 → 2 ≤ e)
    (h : Local G p (depth p e) t₀ x y) (hi : Inverse p (slope G p t₀) v) :
    let t := run G p t₀ v (depth p e-1)
    (0 ≤ t ∧ t < modulus p e) ∧ (p:ℤ)^e ∣ F G t ∧ modulus p e ∣ y-x*t := by
  obtain ⟨hk,eq,hm⟩ := depth_spec he h3
  have hb := run_bounds (G := G) (v := v) hp h.residue (depth p e-1)
  rw [Nat.sub_add_cancel hk] at hb
  obtain ⟨hl,hd⟩ := h.result v hi
  rw [hm,← eq]
  exact ⟨hb,hl.root,hd⟩

/-- The two possible rows (t,-1) and (1,-t) in the original coordinates. -/
theorem local_rows (hp : p.Prime) (he : 1 ≤ e) (h3 : p = 3 → 2 ≤ e)
    (hf : (p:ℤ)^e ∣ G.eval x y) (hh : ¬ (p:ℤ) ∣ G.H x y) :
    (∃ t₀, Local G p (depth p e) t₀ x y ∧
      ∀ v, Inverse p (slope G p t₀) v →
        let t := run G p t₀ v (depth p e-1)
        (0 ≤ t ∧ t < modulus p e) ∧ (p:ℤ)^e ∣ G.eval 1 t ∧
          modulus p e ∣ t*x+(-1)*y) ∨
    ((p:ℤ) ∣ x ∧ Local (swap G) p (depth p e) 0 y x ∧
      ∀ v, Inverse p (slope (swap G) p 0) v →
        let t := run (swap G) p 0 v (depth p e-1)
        (0 ≤ t ∧ t < modulus p e) ∧ (p:ℤ)^e ∣ G.eval t 1 ∧
          modulus p e ∣ 1*x+(-t)*y) := by
  obtain ⟨hk,eq,_⟩ := depth_spec he h3
  rw [← eq] at hf
  rcases local_cover hp hk hf hh with ⟨r,h⟩ | ⟨hx,h⟩
  · refine Or.inl ⟨r,h,?_⟩
    intro v hi
    obtain ⟨hb,hf',hd⟩ := Local.output hp he h3 h hi
    refine ⟨hb,hf',?_⟩
    rw [show ∀ t : ℤ, t*x+(-1)*y = -(y-x*t) from fun t => by ring]
    exact dvd_neg.mpr hd
  · refine Or.inr ⟨hx,h,?_⟩
    intro v hi
    obtain ⟨hb,hf',hd⟩ := Local.output hp he h3 h hi
    unfold F at hf'
    rw [swap_eval] at hf'
    refine ⟨hb,hf',?_⟩
    rw [show ∀ t : ℤ, 1*x+(-t)*y = x-y*t from fun t => by ring]
    exact hd

end SFC3.Lift
