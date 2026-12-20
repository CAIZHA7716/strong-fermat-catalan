import Arc

namespace SFC3.ArcBound

variable {F : Form 4} {G : Form 3} {c w U D b r x y q u v Q T : ℤ}
  {L V R : List ℤ}

def localNum (w u q x : ℤ) := w*u-q*x

theorem integer_chart (hw : 0 < w) (hU : 0 < U) (hr : 0 < r)
    (inside : |b| + r ≤ U) (hq : 0 < q)
    (band : |U*localNum w u q x-b*q| ≤ r*q) (vert : |localNum w v q y| ≤ q)
    (root : (ev (quartic c F) q (localNum w u q x) (localNum w v q y):ℤ) = 0) :
    ∃ t X Y : ℝ, Chart w U b r x y q u v t X Y ∧ ev (quartic c F) 1 X Y = 0 := by
  let i := localNum w u q x
  let j := localNum w v q y
  let X := (i:ℝ)/q
  let Y := (j:ℝ)/q
  let t := ((U:ℝ)*X-b)/r
  have hqp : (0:ℝ) < q := by exact_mod_cast hq
  have hrp : (0:ℝ) < r := by exact_mod_cast hr
  have hx : (q:ℝ)*X = i := mul_div_cancel₀ _ hqp.ne'
  have hy : (q:ℝ)*Y = j := mul_div_cancel₀ _ hqp.ne'
  have he : (r:ℝ)*t = (U:ℝ)*X-b := mul_div_cancel₀ _ hrp.ne'
  refine ⟨t,X,Y,⟨hw,hU,hr,inside,?_,?_,?_,?_,?_⟩,?_⟩
  · apply le_of_mul_le_mul_left _ (mul_pos hqp hrp)
    rw [mul_one,← abs_of_pos (mul_pos hqp hrp),← abs_mul,mul_assoc,he,mul_sub,
      mul_left_comm (q:ℝ) (U:ℝ),hx,abs_of_pos (mul_pos hqp hrp),mul_comm (q:ℝ) (r:ℝ),
      mul_comm (q:ℝ) (b:ℝ)]
    exact_mod_cast band
  · unfold Y
    rw [abs_div,abs_of_pos hqp,div_le_iff₀ hqp,one_mul]
    exact_mod_cast vert
  · rw [he,add_sub_cancel]
  · rw [mul_add,hx]
    simp only [i,localNum,Int.cast_sub,Int.cast_mul]
    ring
  · rw [mul_add,hy]
    simp only [j,localNum,Int.cast_sub,Int.cast_mul]
    ring
  · apply mul_left_cancel₀ (pow_ne_zero 4 hqp.ne')
    rw [mul_zero,← scale,mul_one,hx,hy,ev_cast]
    exact_mod_cast root

/-- The entire pointwise implication, with no supplied real coordinates or bounds. -/
theorem integer_zero (hw : 0 < w) (hU : 0 < U) (hr : 0 < r) (inside : |b| + r ≤ U)
    (hd : 0 < D) (hq : 0 < q) (hq' : q ≤ Q) (hu : |u| ≤ q) (hv : |v| ≤ q)
    (band : |U*localNum w u q x-b*q| ≤ r*q) (vert : |localNum w v q y| ≤ q)
    (root : (ev (quartic c F) q (localNum w u q x) (localNum w v q y):ℤ) = 0)
    (hm : 0 < margin F c D V)
    (res : Eval2 (quartic c F) U D b r (poly V) R)
    (out : Eval2 G (w*D*U) (w*D*U) (D*(x*U+b)) (D*r) (graph U y D V) L)
    (check : Test G (w*D*U) U (residual F c D U V R) Q T L)
    (dvd : T ∣ (ev G q u v:ℤ)) : (ev G q u v:ℤ) = 0 := by
  obtain ⟨_,_,_,h,he⟩ := integer_chart hw hU hr inside hq band vert root
  exact arc_zero h hd hq hq' hu hv he hm res out check dvd

end SFC3.ArcBound
