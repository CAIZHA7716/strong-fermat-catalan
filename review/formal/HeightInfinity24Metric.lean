import HeightInfinity24Mahler

/-! The actual row is (1-U,z-wU). Its squared norm for the fixed
archimedean metric is the hexagonal form divided by sqrt 3. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Fibre.Infinity24
open Real Jet

variable {K : Type} [Field K] {z w : K}

def rowSq (X Y : ℂ) := (‖X‖^2+‖Y‖^2+‖X+Y‖^2)/sqrt 3

def atEmb (φ : K →+* ℂ) (z w U : K) :=
  log (rowSq (φ (1-U)) (φ (z-w*U)))/2

theorem eisen_image (pair : Eisen z w) (φ : K →+* ℂ) :
    Mark.standard (φ z) ∧ φ w=(φ z)^2 := by
  have hs := congrArg φ pair.sum
  have hd := congrArg φ pair.det
  simp only [map_add,map_neg,map_one] at hs
  simp only [map_sub,map_pow,map_neg,map_ofNat] at hd
  have hz : (φ z)^2+φ z+1=0 := by
    linear_combination ((3*φ z-φ w+1)/4)*hs + (1/4)*hd
  exact ⟨Gauss.zeta hz,by linear_combination hs-hz⟩

theorem ellipsoid_eq (pair : Eisen z w) (φ : K →+* ℂ) (U : K) :
    rowSq (φ (1-U)) (φ (z-w*U))=sqrt 3*(‖φ U‖^2+1) := by
  obtain ⟨hz,hw⟩ := eisen_image pair φ
  rw [map_sub,map_one,map_sub,map_mul,hw]
  simpa only [Gauss.ellipsoid,mul_one,norm_one,one_pow,rowSq] using
    Gauss.metric (φ z) (φ U) 1 hz

theorem row_bound (pair : Eisen z w) (φ : K →+* ℂ) (U : K) :
    atEmb φ z w U ≤ log (max 1 ‖φ U‖)+(log 2/2+log 3/4) := by
  let m := max 1 ‖φ U‖
  have h1 : 1≤m := le_max_left _ _
  have h2 : ‖φ U‖≤m := le_max_right _ _
  have hm := zero_lt_one.trans_le h1
  have ha : ‖φ U‖^2+1 ≤ 2*m^2 := by
    have ha := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hb := pow_le_pow_left₀ zero_le_one h1 2
    linarith only [ha,hb]
  rw [atEmb,ellipsoid_eq pair]
  have h := log_le_log (by positivity) (mul_le_mul_of_nonneg_left ha
    (sqrt_nonneg (3:ℝ)))
  rw [log_mul (by positivity) (by positivity : 2*m^2 ≠ 0),
    log_mul (by norm_num) (by positivity : m^2 ≠ 0),log_pow,log_sqrt (by norm_num)] at h
  change _ ≤ log m+_
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

theorem six_sum {U : PairIdx 3 → K} {W : K} (h : ∀ i, (U i)^6=W) (φ : K →+* ℂ) :
    (∑ i, log (max 1 ‖φ (U i)‖))=(block (φ W)).logMahlerMeasure := by
  calc
    _ = ∑ _i : PairIdx 3, (block (φ W)).logMahlerMeasure/6 := by
      apply Finset.sum_congr rfl
      intro i _
      have he : (φ (U i))^6=φ W := by rw [← map_pow,h i]
      rw [block_measure he]
      ring
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
                norm_num [PairIdx]
                ring

variable [CharZero K] {t : ℤ} {N : ℕ} {U : Fin 4 → PairIdx 3 → K} {W : Fin 4 → K}

theorem norm_sum (hN : 0<N) (h : Split4 (((t:ℚ)/N:ℚ):K) U W) (φ : K →+* ℂ) :
    (∑ i : Quad, log (max 1 ‖φ (U i.1 i.2)‖)) =
      (Mahler.coverPoly t N).logMahlerMeasure-lg N := by
  rw [cover_measure hN h φ,add_sub_cancel_left,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => six_sum (h.six i) φ

theorem sum_embedding (hN : 0<N) (pair : Eisen z w)
    (h : Split4 (((t:ℚ)/N:ℚ):K) U W) (φ : K →+* ℂ) :
    (∑ i : Quad, atEmb φ z w (U i.1 i.2)) ≤
      (Mahler.coverPoly t N).logMahlerMeasure-lg N+24*(log 2/2+log 3/4) := by
  have h₀ : Fintype.card Quad=24 := by simp [Quad,PairIdx]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i : Quad => fun _ =>
    row_bound pair φ (U i.1 i.2))).trans
  rw [Finset.sum_add_distrib,norm_sum hN h φ,Finset.sum_const,Finset.card_univ,h₀,
    nsmul_eq_mul,Nat.cast_ofNat]

end FC.Fibre.Infinity24
#print axioms FC.Fibre.Infinity24.ellipsoid_eq
#print axioms FC.Fibre.Infinity24.norm_sum
#print axioms FC.Fibre.Infinity24.sum_embedding
