import EdwardsData
import Locate
import Height23

/-! The Edwards parametrization itself is an explicit input.
We check the descent from height 232 and the exclusion of every small parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace FC.Forms

def EdwardsProjection : Prop := ∀ a b c : ℕ, Primitive (a^2) (b^3) (c^25) →
  ∃ G H u v, (G,H) ∈ models ∧ (val u v G).natAbs=b ∧ (val u v H).natAbs=c^5

def branch (G H : Poly) (l r d : ℤ) : ℕ → Bool
  | 0 => false
  | k+1 =>
    pass G (2^78) l r d || pass H (2^47) l r d ||
      (branch G H (2*l) (l+r) (2*d) k && branch G H (l+r) (2*r) (2*d) k)

def both (G H : Poly) :=
  branch G H (-1) 1 1 15 && branch G.reverse H.reverse (-1) 1 1 15

theorem branch_sound {G H : Poly} {u v l r d : ℤ} {k : ℕ}
    (hv : 16 ≤ v) (hd : 0<d) (hi : l*v ≤ d*u ∧ d*u ≤ r*v)
    (hg : (val u v G).natAbs < 2^78) (hh : (val u v H).natAbs < 2^47)
    (s : branch G H l r d k=true) : False := by
  induction k generalizing l r d with
  | zero => simp [branch] at s
  | succ k ih =>
    simp only [branch,Bool.or_eq_true,Bool.and_eq_true] at s
    rcases s with (s|s)|⟨sl,sr⟩
    · have t := pass_sound hv hd (by norm_num) hi s
      exact (not_le_of_gt hg) (by exact_mod_cast t)
    · have t := pass_sound hv hd (by norm_num) hi s
      exact (not_le_of_gt hh) (by exact_mod_cast t)
    · rcases le_total (2*d*u) ((l+r)*v) with h|h
      · exact ih (by omega) ⟨by linarith only [hi.1],h⟩ sl
      · exact ih (by omega) ⟨h,by linarith only [hi.2]⟩ sr

theorem chart {G H : Poly} {u v : ℤ}
    (hv : 16 ≤ v.natAbs) (hu : u.natAbs ≤ v.natAbs)
    (hg : (val u v G).natAbs < 2^78) (hh : (val u v H).natAbs < 2^47)
    (s : branch G H (-1) 1 1 15=true) : False := by
  by_cases pos : 16 ≤ v
  · exact branch_sound pos (by norm_num) (by norm_num; omega) hg hh s
  · exact branch_sound (by omega : 16 ≤ -v) (by norm_num)
      (u:=-u) (by norm_num; omega) (by rw [abs_sign];exact hg) (by rw [abs_sign];exact hh) s

theorem small {G H : Poly} {u v : ℤ}
    (hg : (val u v G).natAbs < 2^78) (hh : (val u v H).natAbs < 2^47)
    (s : both G H=true) : u.natAbs<16 ∧ v.natAbs<16 := by
  rw [both, Bool.and_eq_true] at s
  by_contra! hn
  rcases le_total u.natAbs v.natAbs with h|h
  · exact chart (by omega) h hg hh s.1
  · exact chart (by omega) h (by rw [val_reverse];exact hg)
      (by rw [val_reverse];exact hh) s.2

def grid : List ℤ := (List.range 31).map fun (i : ℕ) => (i:ℤ)-15

def reject (G H : Poly) (u v : ℤ) :=
  let h := (val u v H).natAbs
  avoids (fun i => i^5) h 2 1024 12 ||
    decide (((val u v G).natAbs ^3).gcd (h^5) ≠ 1)

def inspect (G H : Poly) := grid.all fun u => grid.all fun v => reject G H u v
def cert : Bool := models.all fun p => both p.1 p.2 && inspect p.1 p.2

theorem grid_mem {u : ℤ} (h : u.natAbs < 16) : u ∈ grid := by
  unfold grid
  apply List.mem_map.mpr
  refine ⟨(u+15).toNat, List.mem_range.mpr (by omega),?_⟩
  omega

theorem reject_sound {G H : Poly} {u v : ℤ} {b c : ℕ} (hc : 2 ≤ c) (hc' : c < 1024)
    (hg : (val u v G).natAbs=b) (hh : (val u v H).natAbs=c^5)
    (hp : (b^3).gcd (c^25)=1) (s : reject G H u v=true) : False := by
  simp only [reject,Bool.or_eq_true,decide_eq_true_eq,hg,hh] at s
  rcases s with h|h
  · exact avoids_sound (fun _ _ hij => Nat.pow_le_pow_left hij 5) hc hc' rfl h
  · apply h
    rw [←pow_mul]
    exact hp


theorem descent {a b c : ℕ} (box : Box 232 (a^2) (b^3) (c^25)) :
    b < 2^78 ∧ c^5 < 2^47 ∧ c < 1024 := by
  unfold Box mx at box
  have hb : b^3 < 2^232 := by omega
  have hc : (c^5)^5 < 2^232 := by rw [←pow_mul]; norm_num; omega
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    exact (not_lt_of_ge ((by decide +kernel : (2:ℕ)^232 ≤ (2^78)^3).trans
      (Nat.pow_le_pow_left h 3))) hb
  · by_contra! h
    exact (not_lt_of_ge ((by decide +kernel : (2:ℕ)^232 ≤ (2^47)^5).trans
      (Nat.pow_le_pow_left h 5))) hc
  · by_contra! h
    exact (not_lt_of_ge ((by decide +kernel : (2:ℕ)^232 ≤ (1024^5)^5).trans
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left h 5) 5))) hc

theorem finite25 (ed : EdwardsProjection) (h7 : Covers 2 3 7) (check : cert=true) :
    Finite25 := by
  intro a b c hp box
  by_cases h : c=1
  · subst c
    simp only [one_pow] at hp ⊢
    simpa only [one_pow] using h7 a b 1 (by simpa only [one_pow] using hp)
  have hc : 2 ≤ c := by
    have hpos := hp.2.2.1
    by_cases h0 : c=0
    · simp [h0] at hpos
    · omega
  obtain ⟨hb,hc5,hc'⟩ := descent box
  obtain ⟨G,H,u,v,hmem,hg,hh⟩ := ed a b c hp
  have hrow : (both G H && inspect G H)=true := List.all_eq_true.mp check (G,H) hmem
  rw [Bool.and_eq_true] at hrow
  obtain ⟨hu,hv⟩ := small (u:=u) (v:=v) (G:=G) (H:=H)
    (by rw [hg];exact hb) (by rw [hh];exact hc5) hrow.1
  exfalso
  exact reject_sound hc hc' hg hh hp.2.2.2.2.2.1
    (List.all_eq_true.mp (List.all_eq_true.mp hrow.2 u (grid_mem hu)) v (grid_mem hv))

end FC.Forms
#print axioms FC.Forms.branch_sound
#print axioms FC.Forms.small
#print axioms FC.Forms.finite25
