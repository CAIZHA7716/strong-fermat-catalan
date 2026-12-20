import Sixth
namespace SFC3.Six
variable {x y z : ℕ}

theorem Full.left (h : Full (x*y*z)) (hy : x.Coprime y) (hz : x.Coprime z) :
    Full x := by
  intro p hp h5 hd
  have cy := (hp.coprime_iff_not_dvd.mpr
    ((separate hy hp.one_lt).resolve_left (not_not.mpr hd))).pow_left 6
  have cz := (hp.coprime_iff_not_dvd.mpr
    ((separate hz hp.one_lt).resolve_left (not_not.mpr hd))).pow_left 6
  exact cy.dvd_of_dvd_mul_right (cz.dvd_of_dvd_mul_right
    (h p hp h5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd y) z)))

theorem positive_product (hx : 0<x) (hy : 0<y) (hs : x+y=z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (hd : 27 ∣ x*y*z) (hf : Full (x*y*z)) (hb : Height x y z) : False := by
  have f : Full (y*x*z) := by rw [Nat.mul_comm y x];exact hf
  have g : Full (z*x*y) := by rw [show z*x*y=x*y*z by ring];exact hf
  exact impossible ⟨⟨hx,hy⟩,hs,⟨hxy,hxz,hyz⟩,hd,hf.left hxy hxz,
    f.left hxy.symm hyz,g.left hxz.symm hyz.symm⟩ hb

/-- Heights are requested only in an orientation with a positive sum.
The third coordinate in each implication is then the largest one. -/
def OrientedHeight (x y z : ℕ) :=
  (x+y=z → Height x y z) ∧ (x+z=y → Height x z y) ∧ (y+z=x → Height y z x)

theorem signed {U V W : ℤ} (hu : U ≠ 0) (hv : V ≠ 0) (hw : W ≠ 0) (he : U+V=W)
    (huv : Int.gcd U V = 1) (huw : Int.gcd U W = 1) (hvw : Int.gcd V W = 1)
    (hd : (27:ℤ) ∣ U*V*W) (hf : Full (U*V*W).natAbs)
    (hb : OrientedHeight U.natAbs V.natAbs W.natAbs) : False := by
  have ha : 27 ∣ (U*V*W).natAbs := by
    exact_mod_cast (Int.ofNat_dvd_left.mp (show (↑(27:ℕ):ℤ) ∣ U*V*W from hd))
  simp only [Int.natAbs_mul] at ha hf
  change U.natAbs.Coprime V.natAbs at huv
  change U.natAbs.Coprime W.natAbs at huw
  change V.natAbs.Coprime W.natAbs at hvw
  have hs : U.natAbs+V.natAbs=W.natAbs ∨ U.natAbs+W.natAbs=V.natAbs ∨
      V.natAbs+W.natAbs=U.natAbs := by omega
  rcases hs with e|e|e
  · exact positive_product (by omega) (by omega) e huv huw hvw ha hf (hb.1 e)
  · rw [show U.natAbs*V.natAbs*W.natAbs = U.natAbs*W.natAbs*V.natAbs by ring] at ha hf
    exact positive_product (by omega) (by omega) e huw huv hvw.symm ha hf (hb.2.1 e)
  · rw [show U.natAbs*V.natAbs*W.natAbs = V.natAbs*W.natAbs*U.natAbs by ring] at ha hf
    exact positive_product (by omega) (by omega) e hvw huv.symm huw.symm ha hf (hb.2.2 e)

end SFC3.Six
