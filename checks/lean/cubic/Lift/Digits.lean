import LiftCore
import Mathlib.Data.Int.ModEq

namespace SFC3.Lift

def Inverse (p : ℕ) (a v : ℤ) := ∃ w : ℤ, a*v + p*w = 1
def digit (p : ℕ) (c v : ℤ) := (-c*v) % (p:ℤ)

variable {G : Cubic ℤ} {p k : ℕ} {t t₀ s v a M : ℤ}

theorem inverse_exists (h : IsCoprime (p:ℤ) a) : ∃ v, Inverse p a v := by
  obtain ⟨w,v,hw⟩ := h
  exact ⟨v,w,by linear_combination hw⟩

theorem Inverse.coprime (h : Inverse p a v) : IsCoprime (p:ℤ) a := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,v,by linear_combination hw⟩

theorem Inverse.reuse (h : Inverse p (slope G p t₀) v) (hs : (p:ℤ) ∣ t-t₀) :
    Inverse p (slope G p t) v := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨u,hu⟩ := slope_mod G hs
  exact ⟨w-u*v,by linear_combination hw + v*hu⟩

theorem digit_bounds (hp : p.Prime) (c v : ℤ) :
    0 ≤ digit p c v ∧ digit p c v < p := by
  have h : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  exact ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩

theorem linear_iff (h : Inverse p a v) (c z : ℤ) :
    (p:ℤ) ∣ c + a*z ↔ (p:ℤ) ∣ z-digit p c v := by
  have hc := h.coprime
  obtain ⟨w,hw⟩ := h
  have hd : (p:ℤ) ∣ c+a*digit p c v := by
    refine ⟨c*w-a*((-c*v)/(p:ℤ)),?_⟩
    rw [digit,Int.emod_def]
    linear_combination -c*hw
  rw [show c+a*z = c+a*digit p c v + a*(z-digit p c v) by ring,
      dvd_add_right hd,hc.dvd_mul_left_iff]

theorem digit_iff (hM : 0 < M) (hm : (p:ℤ) ∣ M) (hf : g p * M ∣ F G t)
    (hi : Inverse p (slope G p t) v) (z : ℤ) :
    g p*M*p ∣ F G (t+M*z) ↔ (p:ℤ) ∣ z-digit p (F G t / (g p*M)) v := by
  rw [step_iff G hM hm hf,linear_iff hi]

theorem next_unique (hp : p.Prime) (hM : 0 < M) (hm : (p:ℤ) ∣ M)
    (hf : g p * M ∣ F G t) (hi : Inverse p (slope G p t) v) :
    ∃! z : ℤ, (0 ≤ z ∧ z < p) ∧ g p*M*p ∣ F G (t+M*z) := by
  let z := digit p (F G t / (g p*M)) v
  have hz := digit_bounds hp (F G t / (g p*M)) v
  refine ⟨z,⟨hz,(digit_iff hM hm hf hi z).mpr (by simp [z])⟩,?_⟩
  rintro y ⟨⟨hy,hy'⟩,he⟩
  have hd : (p:ℤ) ∣ y-z := (digit_iff hM hm hf hi y).mp he
  have eq : z % (p:ℤ) = y % (p:ℤ) := Int.modEq_iff_dvd.mpr hd
  exact (Int.emod_eq_of_lt hy hy').symm.trans
    (eq.symm.trans (Int.emod_eq_of_lt hz.1 hz.2))

/-- After n updates the modulus for the direction is p^(n+1). -/
def run (G : Cubic ℤ) (p : ℕ) (t₀ v : ℤ) : ℕ → ℤ
  | 0 => t₀
  | n+1 =>
      let t := run G p t₀ v n
      let M := (p:ℤ)^(n+1)
      t + M * digit p (F G t / (g p*M)) v

structure Level (G : Cubic ℤ) (p k : ℕ) (t₀ t : ℤ) : Prop where
  dir : (p:ℤ) ∣ t-t₀
  root : g p*(p:ℤ)^k ∣ F G t

theorem run_level (hp : p.Prime) (h : Initial G p t₀)
    (hi : Inverse p (slope G p t₀) v) (n : ℕ) :
    Level G p (n+1) t₀ (run G p t₀ v n) := by
  induction n with
  | zero => exact ⟨by simp [run],by simpa [run] using h.root⟩
  | succ n ih =>
    let t := run G p t₀ v n
    let M := (p:ℤ)^(n+1)
    let z := digit p (F G t / (g p*M)) v
    have hm : (p:ℤ) ∣ M := dvd_pow_self _ (Nat.succ_ne_zero n)
    have hM : 0 < M := pow_pos (by exact_mod_cast hp.pos) _
    change Level G p (n+1+1) t₀ (t+M*z)
    constructor
    · rw [show t+M*z-t₀ = (t-t₀)+M*z by ring]
      exact dvd_add ih.dir (hm.mul_right _)
    · rw [pow_succ,← mul_assoc]
      exact (digit_iff hM hm ih.root (hi.reuse ih.dir) z).mpr (by simp [z,t,M])

theorem Level.iff_mod (hp : p.Prime) (h : Initial G p t₀)
    (ht : Level G p k t₀ t) (hs : (p:ℤ) ∣ s-t₀) :
    g p*(p:ℤ)^k ∣ F G s ↔ (p:ℤ)^k ∣ s-t := by
  obtain ⟨v,hv⟩ := inverse_exists (cop hp (h.unitSlope hp))
  have hd : (p:ℤ) ∣ s-1*t := by
    rw [show s-1*t = (s-t₀)-(t-t₀) by ring]
    exact dvd_sub hs ht.dir
  have hx : ¬ (p:ℤ) ∣ 1 := by
    intro he
    exact h.unitH (dvd_trans he (one_dvd _))
  simpa only [one_mul,F] using line_iff hp hx hd (hv.reuse ht.dir).coprime ht.root

theorem lift_unique (hp : p.Prime) (h : Initial G p t₀) (hk : 1 ≤ k) :
    ∃ v : ℤ, Inverse p (slope G p t₀) v ∧
      let t := run G p t₀ v (k-1)
      Level G p k t₀ t ∧ ∀ s, (p:ℤ) ∣ s-t₀ →
        (g p*(p:ℤ)^k ∣ F G s ↔ (p:ℤ)^k ∣ s-t) := by
  obtain ⟨v,hv⟩ := inverse_exists (cop hp (h.unitSlope hp))
  have hl := run_level hp h hv (k-1)
  rw [Nat.sub_add_cancel hk] at hl
  exact ⟨v,hv,hl,fun _ hs => Level.iff_mod hp h hl hs⟩

end SFC3.Lift
