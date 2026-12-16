import ATGLocalCentre
import ATGLocalSigned

/-! Once the centre is fixed, the normalized valuation on all of K
is fixed. Reduce to a unit by cancelling the ramification index
against a suitable integral power of q. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.Local.Cp
open Jet NumberField Spectral IsDedekindDomain WithZero
variable {K : Type} [Field K] [NumberField K] {q : ℕ} [hq : Fact q.Prime]
    {φ : K →+* ℂ_[q]}

theorem unit_of_outside {a : 𝓞 K} (ha : a∉centre φ) : Eqv (val q) (φ (a:K)) 0 := by
  have hn : ‖φ (a:K)‖=1 := le_antisymm (norm_int φ a) (le_of_not_gt ha)
  rw [Eqv,val_apply,hn,weight,ite_eq_right one_ne_zero,Real.log_one,neg_zero,zero_div]

theorem centred_unit {V : HeightOneSpectrum (𝓞 K)} (hc : centre φ=V.asIdeal)
    {x : K} (hx : V.valuation K x=1) : Eqv (val q) (φ x) 0 := by
  obtain ⟨n,d,hnd⟩ := V.exists_primeCompl_mul_eq_of_integer x hx.le
  have hd : d.val∉V.asIdeal := d.property
  have hd' := (V.valuation_eq_one_iff_notMem (K:=K)).mpr hd
  have hn : n∉V.asIdeal := (V.valuation_eq_one_iff_notMem (K:=K)).mp (by
    rw [← hnd,map_mul,hx,hd',mul_one])
  rw [← hc] at hn
  have ha := unit_of_outside hn
  have hb := unit_of_outside (show d.val∉centre φ by rw [hc];exact hd)
  have he := congrArg φ hnd
  rw [map_mul] at he
  change φ x*φ (d.val:K)=φ (n:K) at he
  simpa only [sub_zero] using extract_value (show Eqv (val q) (φ x*φ (d.val:K)) 0
      from he.symm ▸ ha) hb

theorem val_q_zpow (n : ℤ) : Eqv (val q) ((q:ℂ_[q])^n) (n:ℝ) := by
  cases n with
  | ofNat n => simpa using (val_q (q:=q)).pow n
  | negSucc n => simpa [zpow_negSucc] using ((val_q (q:=q)).pow (n+1)).inv

theorem centred_compatible (P : Finite.Over K ⟨q,hq.out⟩)
    (hc : centre φ=P.val) (x : K) :
    val q (φ x)=Finite.valuation K ⟨q,hq.out⟩ P x := by
  by_cases hx : x=0
  · rw [hx,map_zero,AddValuation.map_zero,AddValuation.map_zero]
  let V := Finite.place K ⟨q,hq.out⟩ P
  let e := P.val.ramificationIdx ℤ
  let n := (V.valuation K x).log
  have hvx : V.valuation K x=exp n := (exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm
  have hvq : V.valuation K (q:K)=exp (-1:ℤ)^e := by
    have he := Finite.restrict K ⟨q,hq.out⟩ P hq.out.pos
    change V.valuation K (q:K)=exp (-(q.factorization q:ℤ))^e at he
    rwa [hq.out.factorization,Finsupp.single_eq_same,Nat.cast_one] at he
  have hu : V.valuation K (x^e*(q:K)^n)=1 := by
    rw [map_mul,map_pow, map_zpow₀,hvx,hvq,← exp_nsmul,← exp_nsmul,← exp_zsmul,← exp_add]
    rw [show e • n+n • (e • (-1:ℤ))=0 by
      rw [Int.nsmul_eq_mul,Int.zsmul_eq_mul,Int.nsmul_eq_mul]; ring,exp_zero]
  have hz := centred_unit (V:=V) hc hu
  rw [map_mul,map_pow,map_zpow₀,map_natCast] at hz
  obtain ⟨r,hr⟩ := Jet.finite (val q) (show φ x≠0 by simpa using hx)
  have hh : (e:ℝ)*r+n=0 := ((hr.pow e).mul (val_q_zpow n)).unique hz
  have he : 0<(e:ℝ) := by exact_mod_cast Finite.ram_pos K ⟨q,hq.out⟩ P
  change val q (φ x)=Finite.order e (V.valuation K x)
  rw [show val q (φ x)=↑r from hr,hvx,Finite.order_exp,WithTop.coe_eq_coe,eq_div_iff he.ne']
  linarith only [hh]

end FC.Fibre.ATG.Local.Cp
#print axioms FC.Fibre.ATG.Local.Cp.centred_unit
#print axioms FC.Fibre.ATG.Local.Cp.centred_compatible
