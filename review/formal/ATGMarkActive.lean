import ATGMarkResidue

/-! At offset b the indices strictly above the next index have already been cut. The remaining active row has a single leading coefficient. This includes b=0, i=0 when every row is imposed. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet

variable {A L E : Type} [CommRing A] [CommRing L] [Field E] {v : Val E}
variable {p : Place A L v} {B : Two L} {n b : ℕ}

def cap (b r : ℕ) (j : Ix n) : ℕ := min b j.val + if r≤j.val then 1 else 0

def pivot (p : Place A L v) (B : Two L) (i : Ix n) :=
  p.θ (B 0 0)^i.val * p.θ (B 1 1)^(n-i.val)

theorem cap_top (b : ℕ) (j : Ix n) : cap b (n+1) j=min b j.val := by
  rw [cap,ite_eq_right (not_le.mpr j.isLt),add_zero]

theorem cap_bottom (b : ℕ) (j : Ix n) : cap b (b+1) j=min (b+1) j.val := by
  unfold cap
  split <;> omega

theorem cap_zero (j : Ix n) : cap 0 0 j=1 := by simp [cap]

theorem cap_step (b : ℕ) (i j : Ix n) :
    cap b i.val j=cap b (i.val+1) j+if i=j then 1 else 0 := by
  simp only [cap,Fin.ext_iff]
  split_ifs <;> omega

theorem evaluated_lower (h : p.θ (B 0 1)=0) (i : Ix n) :
    p.θ (ρ n B i i) = pivot p B i := by
  have hc := ρ_diag (B:=B.map p.θ) (by simpa using h) i
  rw [ρ_map] at hc
  exact hc

theorem inactive {i j : Ix n} (hb : b< i.val ∨ b=0) (hne : j≠i)
    (h : p.θ (B 0 1)=0) :
    p.π^(b+1) ∣ ρ n B i j * p.π^(cap b (i.val+1) j) := by
  rcases lt_or_gt_of_ne hne with hl|hl
  · have hj : j.val < i.val := hl
    rw [cap,ite_eq_right (by omega : ¬i.val+1≤j.val),add_zero]
    rcases le_or_gt b j.val with h₁|h₁
    · rw [min_eq_left h₁,pow_succ']
      have hu : p.π∣ρ n B i j := by
        apply (p.ker _).mp
        have hv := ρ_zero (B:=B.map p.θ) (by simpa using h) hl
        rw [ρ_map] at hv
        exact hv
      exact mul_dvd_mul hu dvd_rfl
    rw [min_eq_right h₁.le]
    exact dvd_trans (pow_dvd_pow _ (by omega : b+1≤ i.val)) (ρ_div ((p.ker _).mp h) i j)
  have hj : i.val < j.val := hl
  rw [cap,ite_eq_left (show i.val+1≤j.val by omega),min_eq_left (by omega : b≤j.val)]
  exact dvd_mul_left _ _

def active (p : Place A L v) (B : Two L) (b : ℕ) (i : Ix n) (u : Ix n → A) :=
  ∑ j : Ix n, ρ n B i j * p.π^(cap b (i.val+1) j) * p.σ (u j)

theorem active_read {i : Ix n} (hb : b< i.val ∨ b=0) (h : p.θ (B 0 1)=0) (u : Ix n → A) :
    p.Read b (active p B b i u) (pivot p B i*p.e.θ (u i)) := by
  let f (j : Ix n) := if j=i then pivot p B i*p.e.θ (u i) else 0
  have hs : (∑ j, f j)=pivot p B i*p.e.θ (u i) := by simp [f]
  rw [←hs,active]
  apply Place.sum_read
  intro j _
  by_cases he : j=i
  · subst j
    rw [cap,ite_eq_right (by omega : ¬i.val+1≤ i.val),add_zero,
      min_eq_left (by omega : b≤ i.val),mul_comm _ (p.π^b),mul_assoc]
    simpa only [f,ite_eq_left rfl,map_mul,evaluated_lower h,p.compat] using
      p.offset b (ρ n B i i*p.σ (u i))
  rw [show f j=0 by simp [f,he]]
  exact Place.of_dvd (dvd_mul_of_dvd_left (inactive hb he h) _)

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.active_read
