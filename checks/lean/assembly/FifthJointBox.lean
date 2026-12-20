import FifthDirected
import FifthAtTwo
import FifthAtThree
import FifthAtFive

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 4000
namespace SFC5

def nx (j : Bool) (v : Coeff) : ℤ :=
  if j then -(2*v.a+3*v.b+v.d)+6*(v.e+v.g) else v.d
def ny (j : Bool) (v : Coeff) : ℤ :=
  if j then 2*v.a+3*v.b+v.d+2*(v.e+v.g) else v.d+5*v.g
def dx (j : Bool) : ℤ := if j then 1440 else 40
def dy (j : Bool) : ℤ := if j then 288 else 80
def smallBox (j : Bool) (x y : ℤ) : Prop :=
  if j then |x| ≤ 547 ∧ |y| ≤ 1667 else |x| ≤ 1568 ∧ |y| ≤ 3073

variable {s t k S T : ℤ} {v : Coeff} {j : Bool}

theorem small_integral (ho : ¬(2:ℤ) ∣ s) (hc : IsCoprime s t)
    (he : equation j v = line s t) :
    ∃ x y : ℤ, nx j v=dx j*x ∧ ny j v=dy j*y := by
  have h5 := AtFive.five v hc he
  suffices h : dx j ∣ nx j v ∧ dy j ∣ ny j v by
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
    exact ⟨x,y,hx,hy⟩
  cases j
  · have h2 := AtTwo.plain v ho he
    simp only [dx,dy,nx,ny,Bool.false_eq_true,ite_false] at h5 ⊢
    omega
  · have h2 := AtTwo.unit v ho he
    have h3 := AtThree.unit v hc he
    simp only [dx,dy,nx,ny,ite_true] at h5 ⊢
    omega

theorem base_bounds (hk : 0 < k) (hn : S^5 ≤ k*8*T^5)
    (hp : weightedSide k (s^5) (8*t^5) < S^5) :
    s^2 ≤ S^2 ∧ t^2 ≤ T^2 := by
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hp
  rw [abs_pow] at h1
  rw [abs_mul,abs_pow,abs_of_pos (show (0:ℤ)<8 by decide),←mul_assoc] at h2
  have h3 := lt_of_mul_lt_mul_left (h2.trans_le hn) (by positivity : (0:ℤ) ≤ k*8)
  have hh (x y : ℤ) (h : |x|^5 < y^5) : x^2 ≤ y^2 := by
    have hv := (show Odd 5 by decide).strictMono_pow.lt_iff_lt.mp h
    rw [←sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hv.le _
  exact ⟨hh _ _ h1, hh _ _ h3⟩

theorem plain_limit (hs : s ≠ 0) (ht : t ≠ 0) (hd : Directed s t)
    (he : v.square = line s t) : low v ≤ 409200000000 := by
  obtain ⟨h1,h2⟩ := base_bounds (by decide) (T:=2812000000) (by decide +kernel)
    (three_weight hs ht hd)
  have hh := energy v
  rw [he] at hh
  simp only [high,line] at hh
  apply (sq_le_sq₀ (by unfold low;positivity) (by norm_num)).mp
  linarith only [hh,h1,h2]

theorem unit_limit (hs : s ≠ 0) (ht : t ≠ 0) (hd : Directed s t)
    (ho : ¬(2:ℤ) ∣ s) (hc : IsCoprime s t)
    (he : v.square.timesU = line s t) : low v ≤ 955000000000 := by
  have hp := AtTwo.unit v ho he
  have hq := AtThree.unit v hc he
  obtain ⟨h1,h2⟩ := base_bounds (by decide) (T:=1953125000) (by decide +kernel)
    (four_weight hs ht hd hp.1 hq.1 hq.2.1)
  have hh := energy v
  rw [invU he] at hh
  simp only [high] at hh
  apply (sq_le_sq₀ (by unfold low;positivity) (by norm_num)).mp
  linarith only [hh,h1,h2,sq_nonneg (s-2*t)]

theorem plain_range {x y : ℤ} (h : low v ≤ 409200000000)
    (hx : v.d=40*x) (hy : v.d+5*v.g=80*y) : |x| ≤ 1568 ∧ |y| ≤ 3073 := by
  unfold low at h
  have hu : (40*x)^2 = v.d^2 := by rw [←hx]
  have hv : (80*y)^2 = (v.d+5*v.g)^2 := by rw [←hy]
  have h1 : x^2 < 1569^2 := by
    linarith only [h,hu,sq_nonneg v.a,sq_nonneg v.b,sq_nonneg v.e,sq_nonneg v.g]
  have h2 : y^2 < 3074^2 := by
    linarith only [h,hv,sq_nonneg v.a,sq_nonneg v.b,sq_nonneg v.e,sq_nonneg (520*v.d-181*v.g)]
  rw [←sq_abs x] at h1
  rw [←sq_abs y] at h2
  have := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp h1
  have := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp h2
  omega

theorem unit_range {x y : ℤ} (h : low v ≤ 955000000000)
    (hx : -(2*v.a+3*v.b+v.d)+6*(v.e+v.g)=1440*x)
    (hy : 2*v.a+3*v.b+v.d+2*(v.e+v.g)=288*y) : |x| ≤ 547 ∧ |y| ≤ 1667 := by
  unfold low at h
  have hu := congrArg (fun n : ℤ => n^2) hx
  have hv := congrArg (fun n : ℤ => n^2) hy
  have h1 : x^2 < 548^2 := by
    linarith only [h,hu,
      sq_nonneg (-180*v.a+158*v.b),sq_nonneg (-60*v.a+208*v.d),
      sq_nonneg (360*v.a+274*v.e),sq_nonneg (360*v.a+362*v.g),
      sq_nonneg (-79*v.b+312*v.d),sq_nonneg (474*v.b+411*v.e),
      sq_nonneg (474*v.b+543*v.g),sq_nonneg (624*v.d+137*v.e),
      sq_nonneg (624*v.d+181*v.g),sq_nonneg (822*v.e-1086*v.g)]
  have h2 : y^2 < 1668^2 := by
    linarith only [h,hv,
      sq_nonneg (180*v.a-158*v.b),sq_nonneg (60*v.a-208*v.d),
      sq_nonneg (120*v.a-274*v.e),sq_nonneg (120*v.a-362*v.g),
      sq_nonneg (79*v.b-312*v.d),sq_nonneg (158*v.b-411*v.e),
      sq_nonneg (158*v.b-543*v.g),sq_nonneg (208*v.d-137*v.e),
      sq_nonneg (208*v.d-181*v.g),sq_nonneg (274*v.e-362*v.g)]
  rw [←sq_abs x] at h1
  rw [←sq_abs y] at h2
  have := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp h1
  have := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp h2
  omega

theorem joint_box (hs : s ≠ 0) (ht : t ≠ 0) (hd : Directed s t)
    (ho : ¬(2:ℤ) ∣ s) (hc : IsCoprime s t) (he : equation j v = line s t) :
    ∃ x y : ℤ, nx j v=dx j*x ∧ ny j v=dy j*y ∧ smallBox j x y := by
  obtain ⟨x,y,hx,hy⟩ := small_integral ho hc he
  refine ⟨x,y,hx,hy,?_⟩
  cases j
  · exact plain_range (plain_limit hs ht hd he) hx hy
  · exact unit_range (unit_limit hs ht hd ho hc he) hx hy

end SFC5
#print axioms SFC5.small_integral
#print axioms SFC5.joint_box
