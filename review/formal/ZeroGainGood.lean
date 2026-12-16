import ZeroGain

/-! The range without frequency overlaps. At an unmeasured prime
only the subset of frequencies with two layers carries a possible loss. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FC.Zero
open Gain
variable {P : Profile} {p h g a b : ℝ}

/-- Same unmeasured test throughout, with no slot above the base. -/
theorem single (hp : 2≤p) (cut : ∀ z, p≤z → orderAt P z=0)
    (s : Spectrum P p 0 (-h)) {u : ℝ} (hu : 1≤u) (hv : u<p) :
    isolated 0 (-h) (orderAt P u) ≤ s.values u := by
  have hq : p ≤ p*u := le_mul_of_one_le_right (by linarith) hu
  have hh : p ≤ p^2*u := by
    have ht : p≤p^2 := by nlinarith
    exact ht.trans (le_mul_of_one_le_right (sq_nonneg _) hu)
  have hh' := (s.pivot u hu hv).separate
  rw [cut _ hq,cut _ hh,iso0,zero_div,zero_div,add_zero,add_zero] at hh'
  exact hh'

def Band (P : Profile) (a b : ℝ) : Prop :=
  ∀ u, 1≤u → (orderAt P u=2 ↔ a≤u ∧ u<b)

theorem band_estimate (hp : 2≤p) (hh : 0≤h) (ha : 1≤a) (hab : a≤b) (hb : b≤p)
    (cut : ∀ z, p≤z → orderAt P z=0) (band : Band P a b)
    (v : Valid P p 0 (-h) g) :
    -h*(1/a-1/b)/(mass P:ℝ) ≤ g := by
  obtain ⟨_,_,hm,s,hs⟩ := v
  have solo {u : ℝ} (hu : 1≤u) (hv : u<p) (ht : ¬(a≤u ∧ u<b)) : 0≤s.values u := by
    have hne : orderAt P u≠2 := fun h => ht ((band u hu).mp h)
    have hy := single hp cut s hu hv
    simpa [isolated,hne,I₁] using hy
  have first := part s (L:=0) (a:=1) (b:=a) le_rfl ha (hab.trans hb)
    (fun _ hu hv => solo hu.le (hv.trans_le (hab.trans hb)) (fun q => hv.not_ge q.1))
  have middle := part s (L:= -h) ha hab hb (fun u hu hv => by
    have hu' := ha.trans hu.le
    have hy := single hp cut s hu' (hv.trans_le hb)
    rw [(band u hu').mpr ⟨hu.le,hv⟩,iso2 le_rfl (neg_nonpos.mpr hh)] at hy
    exact hy)
  have last := part s (L:=0) (a:=b) (b:=p) (ha.trans hab) hb le_rfl
    (fun _ hu hv => solo ((ha.trans hab).trans hu.le) hv (fun q => hu.not_ge q.2.le))
  simpa only [zero_mul,zero_add,add_zero] using combine₃ s ha hab hb first middle last hs hm

theorem f_large (hp : 5≤p) (hh : 0≤h) (v : Valid f p 0 (-h) g) : -h/2 ≤ g := by
  have band : Band f 1 4 := by intro u hu;norm_num [orderAt,f]
  have h₀ := band_estimate (by linarith : 2≤p) hh le_rfl (by norm_num : (1:ℝ)≤4)
    (by linarith) (fun _ hz => (cutoff4 (by linarith)).1) band v
  rw [mass_f] at h₀
  exact le_trans (le_of_eq (by ring)) h₀

theorem w_large (hp : 5≤p) (hh : 0≤h) (v : Valid w p 0 (-h) g) : -2/5*h ≤ g := by
  have band : Band w (6/5) 3 := by intro u hu;norm_num [orderAt,w];grind
  have h₀ := band_estimate (by linarith : 2≤p) hh (by norm_num : (1:ℝ)≤6/5)
    (by norm_num : (6:ℝ)/5≤3) (by linarith) (fun _ hz => (cutoff4 (by linarith)).2.1) band v
  rw [mass_w] at h₀
  exact le_trans (le_of_eq (by ring)) h₀

theorem d4_large (hp : 5≤p) (hh : 0≤h) (v : Valid d4 p 0 (-h) g) : -2/5*h ≤ g := by
  have band : Band d4 1 2 := by intro u hu;norm_num [orderAt,d4];grind
  have h₀ := band_estimate (by linarith : 2≤p) hh le_rfl (by norm_num : (1:ℝ)≤2)
    (by linarith) (fun _ hz => (cutoff4 (by linarith)).2.2.1) band v
  rw [mass_d4] at h₀
  exact le_trans (le_of_eq (by ring)) h₀

theorem d5_large (hp : 5≤p) (hh : 0≤h) (v : Valid d5 p 0 (-h) g) : -5/13*h ≤ g := by
  have band : Band d5 1 2 := by intro u hu;norm_num [orderAt,d5];grind
  have h₀ := band_estimate (by linarith : 2≤p) hh le_rfl (by norm_num : (1:ℝ)≤2)
    (by linarith) (fun _ hz => cutoff5 (hp.trans hz)) band v
  rw [mass_d5] at h₀
  exact le_trans (le_of_eq (by ring)) h₀

theorem f3_large (hp : 3≤p) (hh : 0≤h) (v : Valid f3 p 0 (-h) g) : -h/2 ≤ g := by
  have band : Band f3 1 3 := by intro u hu;norm_num [orderAt,f3]
  have hc : ∀ z, p≤z → orderAt f3 z=0 := by
    intro z hz
    norm_num [orderAt,f3]
    grind
  have h₀ := band_estimate (by linarith : 2≤p) hh le_rfl (by norm_num : (1:ℝ)≤3)
    hp hc band v
  rw [mass_f3] at h₀
  exact le_trans (le_of_eq (by ring)) h₀

theorem f2_all (hp : 2≤p) (hh : 0≤h) (v : Valid Local6.f2 p 0 (-h) g) : -h/2 ≤ g := by
  have band : Band Local6.f2 1 2 := by intro u hu;norm_num [orderAt,Local6.f2]
  have hc : ∀ z, p≤z → orderAt Local6.f2 z=0 := by
    intro z hz
    norm_num [orderAt,Local6.f2]
    grind
  have h₀ := band_estimate hp hh le_rfl (by norm_num : (1:ℝ)≤2) hp hc band v
  rw [show (mass Local6.f2:ℝ)=1 by norm_num [mass,Local6.f2]] at h₀
  exact le_trans (le_of_eq (by ring)) h₀

end FC.Zero
#print axioms FC.Zero.f_large
#print axioms FC.Zero.w_large
#print axioms FC.Zero.d4_large
#print axioms FC.Zero.d5_large
#print axioms FC.Zero.f3_large
#print axioms FC.Zero.f2_all
