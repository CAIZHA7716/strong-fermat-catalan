import ParityJet

/-! A single radical controls a close direction and both poles.
Keep the active coordinate in the exact form Δ(1−Δ/(2T)).
The latter factor improves an inadequate log estimate strictly. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.Project12
open Jet Infinity12
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {x T y J : K} {a b m d k : ℝ} {l : Bool}

def rad (T : K) := (T^2-1)/(2*T)

theorem rad_identity (ht : T≠0) (h₂ : (2:K)≠0) :
    2*rad T*T=T^2-1 := by unfold rad;field_simp

theorem rad_factor (ht : T≠0) (h₂ : (2:K)≠0) (l : Bool) :
    (T-eps l)*(1-(T-eps l)/(2*T))=rad T := by
  unfold rad
  cases l <;> simp only [eps,Bool.false_eq_true,ite_false,ite_true] <;> field_simp <;> ring

theorem rad_close (s : Scale v a b) (ht : Eqv v T 0) (hx : Eqv v (T-eps l) d)
    (hd : a<d) (hk : 1≤k) (hl : Log j (rad T) (-k)) : Log j (T-eps l) (-k) := by
  have h₂ := ((diff_two j).log s.two).down
    (show -k≤0-a by linarith only [hk,s.hb,s.sum])
  have hy := hx.div (s.two.mul ht)
  have hp : 0<d-(a+0) := by linarith
  rw [← rad_factor ht.ne s.two.ne l] at hl
  apply Log.improve
  intro u hu h
  let t := min (-k) (d-(a+0)+u)
  have h₁ : t≤ -k := min_le_left _ _
  have h₂' : t≤d-(a+0)+u := min_le_right _ _
  have ht₀ : t≤0 := by linarith
  have hu₀ : u≤0 := by linarith
  have hT : Log j T u := by
    have hD := h.reg hx (by linarith only [s.ha,hd]) (show u≤d+u by linarith only [s.ha,hd])
    have hr : Reg j (eps l) u := ⟨(eps_val _ _).ge,(eps_diff _ _).down hu₀⟩
    have h₀ := hD.add hr hu₀
    rw [sub_add_cancel] at h₀
    simpa only [sub_zero] using h₀.log ht
  have hY := h.div ((h₂.down hu.le).mul hT s.two.ne ht.ne hu₀)
    hx.ne (mul_ne_zero s.two.ne ht.ne) hu₀
  have hU := hY.one_sub hy.ge hp ht₀ h₂'
  rw [mul_comm] at hl
  exact ⟨t,lt_min hu (by linarith), (hl.down h₁).cancel hU (hy.ge.one_sub hp).ne hx.ne ht₀⟩

theorem rad_pole (s : Scale v a b) (ht : Eqv v T d) (hd : 0<d)
    (hk : 1≤k) (hl : Log j (rad T) (-k)) : Log j T (-k) := by
  have h₂ := ((diff_two j).log s.two).down
    (show -k≤0-a by linarith only [hk,s.hb,s.sum])
  have he := rad_identity ht.ne s.two.ne
  have hw := ht.pow 2
  rw [Nat.cast_ofNat] at hw
  have hx := (val_one v).sub_right hw.ge (by linarith)
  have hn : rad T≠0 := by intro h;apply hx.ne;rw [← he,h];ring
  apply Log.improve
  intro u hu h
  let t := min (-k) (2*d+u)
  have h₁ : t≤ -k := min_le_left _ _
  have h₂' : t≤2*d+u := min_le_right _ _
  have ht₀ : t≤0 := by linarith
  have hD := ((h.repeat_pow ht.ne (by linarith) 2).reg hw (by linarith) h₂').sub
    (reg_one j ht₀) ht₀
  have hU := (hD.log hx).down (show t≤t-0 by simp)
  rw [← he] at hU
  have hL := (h₂.mul hl s.two.ne hn (by linarith)).down h₁
  exact ⟨t,lt_min hu (by linarith),hU.cancel hL (mul_ne_zero s.two.ne hn) ht.ne ht₀⟩

variable [CharZero K]

theorem rad_sq (hf : root J x) : rad (x^3)^2=J := by
  have hx := root_ne hf
  unfold rad
  unfold root at hf
  field_simp
  linear_combination hf

theorem split_cube (hx : x≠0) : half x+rad (x^3)=x^3 := by
  unfold half rad;field_simp;ring

end FC.Fibre.Project12
#print axioms FC.Fibre.Project12.rad_close
#print axioms FC.Fibre.Project12.rad_pole
#print axioms FC.Fibre.Project12.rad_sq
