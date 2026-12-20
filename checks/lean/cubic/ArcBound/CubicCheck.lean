import PowerError

namespace SFC3.ArcBound

def extra (G : Form 3) (S U E : ℤ) := mass G * U * E * (S + U*E)^2

def cost (G : Form 3) (S U E : ℤ) (L : List ℤ) :=
  sup12 L + extra G S U E * S^3 * 4096

def Test (G : Form 3) (S U E Q T : ℤ) (L : List ℤ) : Prop :=
  cost G S U E L * Q^3 < S^6*T*4096

variable {G : Form 3} {S U E Q T q u v : ℤ} {L : List ℤ} {t a z w : ℝ}

theorem cubic_error (G : Form 3) (hs : 0 < S) (ha : |a| ≤ (S:ℝ)) (hz : |z| ≤ (S:ℝ))
    (he : |z-w| ≤ (U:ℝ)*E) :
    |ev G (S:ℝ) a z - ev G (S:ℝ) a w| ≤ (extra G S U E:ℝ) := by
  have hsp : (0:ℝ) < S := by exact_mod_cast hs
  have hm : (S:ℝ) ≤ ((S + U*E:ℤ):ℝ) := by
    push_cast
    linarith only [(abs_nonneg _).trans he]
  have hw : |w| ≤ ((S+U*E:ℤ):ℝ) := by
    push_cast
    have h := abs_add_le (w-z) z
    rw [sub_add_cancel,abs_sub_comm w z] at h
    linarith only [h,hz,he]
  have h := form_error G ((abs_of_pos hsp).trans_le hm) (ha.trans hm) (hz.trans hm) hw he
  rw [weight_diag] at h
  refine h.trans_eq ?_
  unfold extra
  norm_num
  ring

theorem scaled_error (hs : 0 < S) (ht : |t| ≤ 1)
    (ha : |a| ≤ (S:ℝ)) (hz : |z| ≤ (S:ℝ)) (he : |z-w| ≤ (U:ℝ)*E)
    (hl : val t L = cleared G (S:ℝ) (S:ℝ) a w) :
    4096*(S:ℝ)^3*|ev G (S:ℝ) a z| ≤ (cost G S U E L:ℝ) := by
  have hsp : (0:ℝ) < S := by exact_mod_cast hs
  have h₁ := sup12_spec ht L
  rw [hl,cleared_diag _ hsp,abs_mul,abs_of_pos (pow_pos hsp 3)] at h₁
  have h₂ := cubic_error G hs ha hz he
  have h₃ := abs_add_le (ev G (S:ℝ) a z-ev G (S:ℝ) a w) (ev G (S:ℝ) a w)
  rw [sub_add_cancel] at h₃
  rw [cost,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  linarith only [h₁,mul_le_mul_of_nonneg_left
    (h₃.trans (add_le_add h₂ le_rfl)) (show 0 ≤ (S:ℝ)^3 by positivity)]

theorem point_scale (G : Form 3) (hx : (q:ℝ)*a = (S:ℝ)*u) (hy : (q:ℝ)*z = (S:ℝ)*v) :
    (S:ℝ)^3*((ev G q u v:ℤ):ℝ) = (q:ℝ)^3*ev G (S:ℝ) a z := by
  rw [← ev_cast,← scale,← scale,hx,hy,mul_comm (q:ℝ) (S:ℝ)]

theorem small_value (hs : 0 < S) (hq : 0 < q) (hq' : q ≤ Q)
    (hx : (q:ℝ)*a = (S:ℝ)*u) (hy : (q:ℝ)*z = (S:ℝ)*v)
    (hc : 4096*(S:ℝ)^3*|ev G (S:ℝ) a z| ≤ (cost G S U E L:ℝ))
    (check : Test G S U E Q T L) : |(ev G q u v:ℤ)| < T := by
  have hsp : (0:ℝ) < S := by exact_mod_cast hs
  have hqp : (0:ℝ) < q := by exact_mod_cast hq
  have hp := congrArg abs (point_scale G hx hy)
  rw [abs_mul,abs_mul,abs_of_pos (pow_pos hsp _),abs_of_pos (pow_pos hqp _)] at hp
  have hq3 : (q:ℝ)^3 ≤ (Q:ℝ)^3 := pow_le_pow_left₀ hqp.le (by exact_mod_cast hq') _
  have hc0 : 0 ≤ (cost G S U E L:ℝ) := le_trans (by positivity) hc
  have hh : (cost G S U E L:ℝ)*(Q:ℝ)^3 < (S:ℝ)^6*T*4096 := by
    unfold Test at check
    exact_mod_cast check
  have h := (mul_le_mul hc hq3 (pow_pos hqp 3).le hc0).trans_lt hh
  have hsmall : |((ev G q u v:ℤ):ℝ)| < (T:ℝ) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (S:ℝ)^6*4096 by positivity)
    linarith only [h,congrArg (fun x => (S:ℝ)^3*x) hp]
  exact_mod_cast hsmall

theorem dvd_zero_of_small {x : ℤ} (hd : T ∣ x) (hs : |x| < T) : x = 0 := by
  by_contra hn
  exact (not_le_of_gt hs) (Int.le_of_dvd (abs_pos.mpr hn) (by
    rcases le_total 0 x with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h,dvd_neg]))

end SFC3.ArcBound
