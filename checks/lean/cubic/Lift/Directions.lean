import Digits

namespace SFC3.Lift

variable {G : Cubic ℤ} {p k : ℕ} {t t₀ x y v : ℤ}

/-- At 3 all representatives of the same direction agree for the test modulo 9. -/
theorem first_test (hp : p.Prime) (hx : ¬ (p:ℤ) ∣ x)
    (hdir : (p:ℤ) ∣ y-x*t₀) :
    g p*p ∣ G.eval x y ↔ g p*p ∣ F G t₀ := by
  obtain ⟨w,hw⟩ := divided G x t₀ hdir
  rw [show x*t₀+(y-x*t₀) = y by ring] at hw
  have hc := cop hp hx
  have hu : IsCoprime (g p*p) (x^3) :=
    ((hc.of_isCoprime_of_dvd_left (g_dvd p)).mul_left hc).pow_right
  rw [hw,dvd_add_left ((mul_dvd_mul_left (g p) hdir).mul_right _),hu.dvd_mul_left_iff]

theorem initial_of_vector (hp : p.Prime) (hk : 1 ≤ k) (hx : ¬ (p:ℤ) ∣ x)
    (hdir : (p:ℤ) ∣ y-x*t₀)
    (hf : g p*(p:ℤ)^k ∣ G.eval x y) (hh : ¬ (p:ℤ) ∣ G.H x y) :
    Initial G p t₀ := by
  constructor
  · apply (first_test hp hx hdir).mp
    exact dvd_trans (mul_dvd_mul_left (g p) (dvd_pow_self _ (by omega : k ≠ 0))) hf
  · intro bad
    exact hh ((dvd_sub_left (bad.mul_left (x^2))).mp (H_mod G hdir))

theorem line_of_level (hp : p.Prime) (hx : ¬ (p:ℤ) ∣ x)
    (hdir : (p:ℤ) ∣ y-x*t₀) (h : Initial G p t₀) (hl : Level G p k t₀ t) :
    g p*(p:ℤ)^k ∣ G.eval x y ↔ (p:ℤ)^k ∣ y-x*t := by
  obtain ⟨v,hv⟩ := inverse_exists (cop hp (h.unitSlope hp))
  apply line_iff hp hx _ (hv.reuse hl.dir).coprime hl.root
  rw [show y-x*t = (y-x*t₀)-x*(t-t₀) by ring]
  exact dvd_sub hdir (hl.dir.mul_left _)

/-- Any inverse of the initial slope works at every subsequent step. -/
theorem vector_run (hp : p.Prime) (hk : 1 ≤ k) (hx : ¬ (p:ℤ) ∣ x)
    (hdir : (p:ℤ) ∣ y-x*t₀) (h : Initial G p t₀) (hi : Inverse p (slope G p t₀) v) :
    let t := run G p t₀ v (k-1)
    Level G p k t₀ t ∧ (g p*(p:ℤ)^k ∣ G.eval x y ↔ (p:ℤ)^k ∣ y-x*t) := by
  have hl := run_level hp h hi (k-1)
  rw [Nat.sub_add_cancel hk] at hl
  exact ⟨hl,line_of_level hp hx hdir h hl⟩

theorem first_residue (hp : p.Prime) (hx : ¬ (p:ℤ) ∣ x) (y : ℤ) :
    ∃ t₀ : ℤ, 0 ≤ t₀ ∧ t₀ < p ∧ (p:ℤ) ∣ y-x*t₀ := by
  obtain ⟨u,hu⟩ := inverse_exists (cop hp hx)
  let r := digit p (-y) u
  have h := digit_bounds hp (-y) u
  refine ⟨r,h.1,h.2,?_⟩
  have hr := (linear_iff hu (-y) r).mpr (by simp [r])
  rw [show y-x*r = -(-y+x*r) by ring]
  exact dvd_neg.mpr hr

def swap (G : Cubic ℤ) : Cubic ℤ := ⟨G.D,G.C,G.B,G.A⟩

theorem swap_eval (G : Cubic ℤ) (x y : ℤ) : (swap G).eval y x = G.eval x y := by
  simp only [swap,Cubic.eval]
  ring

theorem swap_H (G : Cubic ℤ) (x y : ℤ) : (swap G).H y x = G.H x y := by
  simp only [swap,Cubic.H,quad,Cubic.U,Cubic.V,Cubic.W]
  ring

structure Local (G : Cubic ℤ) (p k : ℕ) (t₀ x y : ℤ) : Prop where
  unitX : ¬ (p:ℤ) ∣ x
  residue : 0 ≤ t₀ ∧ t₀ < p
  dir : (p:ℤ) ∣ y-x*t₀
  initial : Initial G p t₀
  inverse : ∃ v, Inverse p (slope G p t₀) v
  result : ∀ v, Inverse p (slope G p t₀) v →
    let t := run G p t₀ v (k-1)
    Level G p k t₀ t ∧ (p:ℤ)^k ∣ y-x*t

theorem local_of_vector (hp : p.Prime) (hk : 1 ≤ k) (hx : ¬ (p:ℤ) ∣ x)
    (hr : 0 ≤ t₀ ∧ t₀ < p) (hdir : (p:ℤ) ∣ y-x*t₀)
    (hf : g p*(p:ℤ)^k ∣ G.eval x y) (hh : ¬ (p:ℤ) ∣ G.H x y) :
    Local G p k t₀ x y := by
  have h := initial_of_vector hp hk hx hdir hf hh
  refine ⟨hx,hr,hdir,h,inverse_exists (cop hp (h.unitSlope hp)),?_⟩
  intro v hv
  obtain ⟨hl,e⟩ := vector_run hp hk hx hdir h hv
  exact ⟨hl,e.mp hf⟩

/-- The Hessian unit condition already rules out two nonunit coordinates. -/
theorem local_cover (hp : p.Prime) (hk : 1 ≤ k)
    (hf : g p*(p:ℤ)^k ∣ G.eval x y) (hh : ¬ (p:ℤ) ∣ G.H x y) :
    (∃ t₀, Local G p k t₀ x y) ∨ ((p:ℤ) ∣ x ∧ Local (swap G) p k 0 y x) := by
  by_cases hx : (p:ℤ) ∣ x
  · have hy : ¬ (p:ℤ) ∣ y := by
      intro hy
      apply hh
      unfold Cubic.H quad
      rw [sq,sq]
      exact dvd_add (dvd_sub ((hx.mul_right _).mul_left _) ((hx.mul_left _).mul_right _))
        ((hy.mul_right _).mul_left _)
    refine Or.inr ⟨hx,local_of_vector hp hk hy ⟨le_rfl,by exact_mod_cast hp.pos⟩
      (by simpa using hx) ?_ ?_⟩
    · rwa [swap_eval]
    · rwa [swap_H]
  · obtain ⟨r,hl,hu,hr⟩ := first_residue hp hx y
    exact Or.inl ⟨r,local_of_vector hp hk hx ⟨hl,hu⟩ hr hf hh⟩

end SFC3.Lift
