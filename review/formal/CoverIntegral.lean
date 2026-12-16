import Offers

/-! The 24-point cover. One W-root contributes six U's and the
other three contribute eighteen. Each group is split equally between
two flags when the group is active. All height corrections at 3 are
included in the per-point input; the dyadic content is credited later. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre
open Gain Local24 Real Refined

def regular24 : Duo := ⟨⟨3,2,1.364⟩,⟨3,2,1.037⟩⟩
def two24 : Duo := ⟨⟨2,1,0.835⟩,⟨2,1,0.537⟩⟩
def three24 : Duo := ⟨⟨3/2,1/2,0.465⟩,⟨5/2,3/2,0.806⟩⟩
def step24 : Duo := ⟨⟨1,1,0.482⟩,⟨1,1,0.366⟩⟩

theorem regular24_le {t : ℝ} (ht : 0≤t) :
    g₀ + t*inc ≤ blend (regular24.read step24 f t) :=
  Duo.regular (a:=regular24) (b:=step24) (P:=f)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [Admissible,f]) (by decide +kernel) ht

theorem two24_le : g₂ ≤ blend (two24.read step24 f 0) := by
  have h : g₂ + 0*inc ≤ blend (two24.read step24 f 0) :=
    Duo.regular (a:=two24) (b:=step24) (P:=f)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by norm_num [Admissible,f]) (by decide +kernel) (by norm_num)
  simpa using h

theorem three24_le {t : ℝ} (ht : 0≤t) :
    g₃ + t*inc ≤ blend (three24.read step24 f t (1/2)) :=
  Duo.ramified (a:=three24) (b:=step24) (P:=f)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [Admissible,f]) (by decide +kernel) ht

abbrev Group := Pay × Pay
def Group.mean (p : Group) := (blend p.1+3*blend p.2)/4
def same (p : Pay) : Group := (p,p)

def wants2 (b c : ℕ) : Group :=
  if b=0 then
    if c=0 then same (flat (-loss2 1))
    else (flat (-loss2 (max 0 (2-((c:ℝ)-6)/6))),flat (-loss2 (max 0 (2-((c:ℝ)-6)/18))))
  else if b=3 then same (flat (-loss2 (1/2)))
  else if b=6 then same (two24.read step24 f 0)
  else (regular24.read step24 f ((b:ℝ)-7),two24.read step24 f 0)

def wants3 (b c : ℕ) : Group :=
  if b=0 then
    if c=0 then same (flat (-loss3 (5/4)))
    else (flat (-loss3 (1/2)),flat (-loss3 (max (1/2) (3-1/2-(1/3+(c:ℝ)/18)))))
  else (three24.read step24 f ((b:ℝ)-3) (1/2),flat (-loss3 (7/6)))

def wants0 (b c : ℕ) : Group :=
  if b=0 then
    if c=0 then same (flat 0)
    else (flat 0,flat (-(1/2)*max 0 (1-(c:ℝ)/18)))
  else (regular24.read step24 f ((b:ℝ)-3),flat 0)

@[simp] theorem mean_same (p : Pay) : Group.mean (same p)=blend p := by
  unfold Group.mean same
  dsimp
  ring

theorem two24_bound (b c : ℕ) (hb : 3∣b) : twoRaw b c ≤ Group.mean (wants2 b c) := by
  unfold twoRaw wants2
  split
  · split
    · simp
    · simp only [Group.mean,blend_flat,pole2]; exact le_of_eq (by ring)
  split
  · simp
  split
  · simpa only [mean_same] using two24_le
  obtain ⟨k,hk⟩ := hb
  have hx : 7 ≤ (b:ℝ) := by exact_mod_cast (show 7≤b by omega)
  simp only [Group.mean]
  linarith only [regular24_le (sub_nonneg.mpr hx),two24_le]

theorem three24_bound (b c : ℕ) (hb : 3∣b) (hc : c=0 ∨ 13≤c) :
    atThree b ≤ Group.mean (wants3 b c) := by
  unfold atThree wants3
  split
  · apply (min_le_left _ _).trans
    split
    · simp
    next he =>
      have hm : 13≤(c:ℝ) := by exact_mod_cast hc.resolve_left he
      have h : max (1/2) (3-1/2-(1/3+(c:ℝ)/18)) ≤ 13/9 :=
        max_le (by norm_num) (by linarith only [hm])
      generalize max (1/2) (3-1/2-(1/3+(c:ℝ)/18)) = s at h ⊢
      have he' : max 0 ((2*s-1)/9) ≤ 17/81 := max_le (by norm_num) (by linarith only [h])
      simp only [Group.mean,blend_flat]
      norm_num [loss3]
      linarith only [h,he']
  next he =>
    have h : 3 ≤ (b:ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega : 0<b) hb
    simp only [Group.mean,blend_flat]
    linarith only [three24_le (sub_nonneg.mpr h)]

theorem good24 (b c : ℕ) (hb : 3∣b) :
    ordinary b c ≤ Group.mean (wants0 b c) := by
  unfold ordinary wants0
  split
  · split
    · simp
    · simp only [Group.mean,blend_flat]; exact le_of_eq (by ring)
  next he =>
    have h : 3 ≤ (b:ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega : 0<b) hb
    simp only [Group.mean,blend_flat]
    linarith only [regular24_le (sub_nonneg.mpr h)]

def asks24 (q b c : ℕ) : Group :=
  if q=2 then wants2 b c else if q=3 then wants3 b c else wants0 b c
def ask24 (q b c : ℕ) := quadPay (asks24 q b c).1 (asks24 q b c).2

theorem ask24_bound {q b c : ℕ} (hb : 3∣b) (hc : c=0 ∨ 13≤c) :
    (Fintype.card Quad : ℝ)*rawGain q b c ≤ ∑ i, ask24 q b c i := by
  unfold ask24
  rw [sum_quad]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change rawGain q b c ≤ Group.mean (asks24 q b c)
  unfold rawGain asks24
  split
  · exact two24_bound b c hb
  split
  · exact three24_bound b c hb hc
  · exact good24 b c hb

def arch24 (t : ℤ) (C : ℕ) :=
  (Mahler.complexModel t C).logMahlerMeasure/24 + log 2/2 + log 3/4

def TwentyFour (B C : ℕ) (t : ℤ) :=
  Realized B C (arch24 t C) (Fees.fee Fees.F) ask24

theorem read24 {b c n : ℕ} {t : ℤ} (hn : 13≤n) (h : TwentyFour (b^3) (c^n) t) :
    Nonempty (Estimate (b^3) (c^n) rawGain (rawAmount24 t (c^n))) := by
  refine assemble h ?_
  intro q _
  apply ask24_bound _ (order_ge hn c q)
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact dvd_mul_right _ _

end FC.Fibre
#print axioms FC.Fibre.read24
