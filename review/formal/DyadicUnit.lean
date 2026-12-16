import JetDominant
import JetEta

/-! Nonshallow dyadic centers. Instead of adjoining a root in an
unramified extension we recover all needed coefficients from one
relation H(1-H)^3 = k(1+8H)^3. The only tie is broken by the
extra factor 4 in the logarithmic derivative of a fourth power. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
  {x y k : K} {a b d t : ℝ}

theorem Log.one_add (h : Log j x d) (hx : Eqv v x a) (ha : 0<a)
    (ht : t≤0) (h₁ : t≤a+d) : Log j (1+x) t := by
  have hd := ((diff_one j).down ht).add ((h.diff hx.ge).down h₁)
    (val_one v).ge (hx.ge.down ha.le) ht
  simpa only [sub_zero] using hd.log ((val_one v).add_ge hx.ge ha)

theorem Log.unit_sub (h : Log j x d) (hx : Ge v x 0) (hu : Eqv v (1-x) 0)
    (ht : t≤0) (h₁ : t≤d) : Log j (1-x) t := by
  have ha := ((diff_one j).down ht).sub ((h.diff hx).down (by linarith)) (val_one v).ge hx ht
  simpa only [sub_zero] using ha.log hu

theorem Log.small_add (hx : Eqv v x a) (ha : 0<a) (h : Log j (x*(1+x)) (-1)) :
    Log j x (-1) := by
  apply Log.improve
  intro d hd hl
  let t := min (-1) (a+d)
  have ht₁ : t≤-1 := min_le_left _ _
  have ht₂ : t≤a+d := min_le_right _ _
  have ht : t≤0 := by linarith
  have hh := hl.one_add hx ha ht ht₂
  rw [mul_comm] at h
  exact ⟨t,lt_min hd (by linarith), (h.down ht₁).cancel hh
    ((val_one v).add_ge hx.ge ha).ne hx.ne ht⟩

theorem unit_tie (s : Scale v 1 0) (hx : Eqv v x 0) (hy : Eqv v (1-x) 0)
    (h : Log j x d) (hd : d< -1) (ht : t≤-1) (ht' : t≤1+d)
    (hR : Log j (x*(1-x)^3) t) : Log j x t := by
  let y := 1-x
  have ht0 : t≤0 := by linarith
  have hl := h.unit_sub hx.ge hy (by linarith : d≤0) le_rfl
  have h4 : Reg j (y^4) t := (fourth_at_two s hy hl ht0 (by linarith)).reg
    (hy.pow 4) (by norm_num) (by simp)
  have h3 : Reg j (x*y^3) t := hR.reg (hx.mul (hy.pow 3)) (by norm_num) (by simp)
  have h' := h3.add h4 ht0
  rw [show x*y^3+y^4=y^3 by unfold y;ring] at h'
  have hL := (h'.log (hy.pow 3)).root hy.ne
    (show Eqv v ((3:ℕ):K) 0 by simpa using s.three) (by norm_num;linarith)
  have hL' : Log j y t := hL.down (by simp)
  have hx' : Eqv v (1-y) 0 := by simpa [y] using hx
  simpa only [y,sub_sub_cancel] using hL'.unit_sub hy.ge hx' ht0 le_rfl

theorem centre_log (s : Scale v 1 0)
    (hx : Eqv v x a) (ha : a=0 ∨ 1≤a) (hy : Eqv v (1-x) b) (hb : b=0 ∨ 1≤b)
    (hk : k≠0) (hK : Log j k (-1)) (h8 : Log j 8 (-1))
    (e : x*(1-x)^3=k*(1+8*x)^3) : Log j x (-1) := by
  have ha₀ : 0≤a := by rcases ha with h|h <;> linarith
  apply Log.improve
  intro d hd hl
  let t := min (-1) (1+d)
  have ht₁ : t≤-1 := min_le_left _ _
  have ht₂ : t≤1+d := min_le_right _ _
  have ht : t≤0 := by linarith
  have h₈ := s.eight.mul hx
  have h₈' : 0<3*1+a := by linarith
  have hW := ((h8.down hd.le).mul hl s.eight.ne hx.ne (by linarith)).one_add
    h₈ h₈' ht (by linarith)
  have hW' := ((val_one v).add_ge h₈.ge h₈').ne
  have hR : Log j (x*(1-x)^3) t := by
    rw [e];exact (hK.down ht₁).mul (hW.repeat_pow hW' ht 3) hk (pow_ne_zero 3 hW') ht
  refine ⟨t,lt_min hd (by linarith),?_⟩
  rcases ha with rfl|ha
  · rcases hb with rfl|hb
    · exact unit_tie s hx hy hl hd ht₁ ht₂ hR
    have hdt : d≤t := le_min hd.le (by linarith)
    have hc := (hR.down hdt).cancel hl hx.ne (pow_ne_zero 3 hy.ne) (by linarith)
    have hl' := hc.root hy.ne (show Eqv v ((3:ℕ):K) 0 by simpa using s.three) (by linarith)
    have hg := hl'.one_sub hy.ge (by linarith) ht (by linarith)
    rwa [sub_sub_cancel] at hg
  · have hL := hl.one_sub hx.ge (by linarith) ht (by linarith)
    rw [mul_comm] at hR
    exact hR.cancel (hL.repeat_pow hy.ne ht 3) (pow_ne_zero 3 hy.ne) hx.ne ht

end FC.Jet
#print axioms FC.Jet.centre_log
