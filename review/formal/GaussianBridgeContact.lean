import GaussianBridgePlace

/-! The finite scaled row. The dyadic depth comes from a sum and a
product, and every good active place meets just one family of flags. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.Gauss

structure Frame (K : Type) [Field K] (x z : ℕ) where
  ι : K
  ζ : K
  r : K
  l : K
  m : K
  hi : ι^2= -1
  hz : ζ^2+ζ+1=0
  hf : r^2*C x z ι= -B x z ι
  hl : l^3=1+r
  hm : m^3=1-r

variable {K : Type} [Field K] {x y z q : ℕ} {v : Val K}
def Frame.U (f : Frame K x z) := f.l/f.m
def Frame.valrow (f : Frame K x z) (v : Val K) :=
  min (v (f.m-f.l)) (v (f.ζ*f.m-f.ζ^2*f.l))

theorem val_cancel {a b : K} {s t : ℝ} (hab : v (a*b)=↑s) (hb : v b=↑t) :
    v a=↑(s-t) := by
  have hn : a≠0 := by
    intro e
    rw [e,zero_mul,v.map_zero] at hab
    exact WithTop.coe_ne_top hab.symm
  rw [v.map_mul,finite v hn,hb,← WithTop.coe_add,WithTop.coe_eq_coe] at hab
  rw [finite v hn,WithTop.coe_eq_coe]
  linarith only [hab]

theorem val_root {a : K} {s : ℝ} {n : ℕ} (hn : 0<n) (h : v (a^n)=↑s) :
    v a=↑(s/n) := by
  have h0 : a≠0 := by
    intro e
    rw [e,zero_pow hn.ne',v.map_zero] at h
    exact WithTop.coe_ne_top h.symm
  rw [valpow v (finite v h0) n,WithTop.coe_eq_coe] at h
  rw [finite v h0,WithTop.coe_eq_coe,eq_div_iff (by positivity : (n:ℝ)≠0),mul_comm,h]

theorem Frame.product (f : Frame K x z) :
    ((1+f.r)*(1-f.r))*C x z f.ι=2*(z:K)^3 := by
  rw [← bc_sum x z f.ι]
  linear_combination -f.hf

theorem Frame.valrow_le (f : Frame K x z) (v : Val K) {a b : ℝ}
    (hl : v f.l=↑a) (hm : v f.m=↑b) : ↑(min a b) ≤ f.valrow v := by
  have ha : ↑(min a b) ≤ v f.l := hl.symm ▸ WithTop.coe_le_coe.mpr (min_le_left _ _)
  have hb : ↑(min a b) ≤ v f.m := hm.symm ▸ WithTop.coe_le_coe.mpr (min_le_right _ _)
  refine le_min (v.map_le_sub hb ha) (v.map_le_sub ?_ ?_)
  · rw [v.map_mul,val_zeta v f.hz,WithTop.coe_zero,zero_add];exact hb
  · rw [v.map_mul,valpow v (val_zeta v f.hz) 2,mul_zero,WithTop.coe_zero,zero_add]
    exact ha

variable [CharZero K]
theorem Frame.signs (f : Frame K x z) (hz : 0<z) : 1+f.r≠0 ∧ 1-f.r≠0 := by
  have h : ((1+f.r)*(1-f.r))*C x z f.ι≠0 := by
    rw [f.product]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast hz.ne'))
  have h' := left_ne_zero_of_mul h
  exact ⟨left_ne_zero_of_mul h',right_ne_zero_of_mul h'⟩

theorem Frame.eqn (f : Frame K x z) (hz : 0<z) : f.U^3*(1-f.r)=1+f.r := by
  rw [Frame.U,div_pow,f.hl,f.hm,div_mul_cancel₀ _ (f.signs hz).2]

theorem val_r (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (v : Val K) :
    v f.r = ↑((ord v (B x z f.ι)-ord v (C x z f.ι))/2) := by
  obtain ⟨hb,hc⟩ := ne_BC hp he f.hi
  have h : v (f.r^2*C x z f.ι)=↑(ord v (B x z f.ι)) :=
    by rw [f.hf,v.map_neg,finite v hb]
  simpa only [Nat.cast_ofNat] using
    val_root (by decide : 0<2) (val_cancel h (finite v hc))

theorem dyadic_sides (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v 2) :
    let k := z.factorization 2
    let a := ord v (1+f.r)
    let b := ord v (1-f.r)
    (k=0 ∧ a=1/2 ∧ b=1/2) ∨ (0<k ∧ ((a=1 ∧ b=3*k) ∨ (b=1 ∧ a=3*k))) := by
  intro k a b
  have hz := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  have h2 : v 2=↑(1:ℝ) := by simpa only [ite_true] using val_two hv
  have hc : v (C x z f.ι)=↑(0:ℝ) := by
    rw [finite v (ne_BC hp he f.hi).2,(units_BC hp he f.hi hv (Sums.six_orders hp he).1).2]
  have ha : v (1+f.r)=↑a := finite v (f.signs hz).1
  have hb : v (1-f.r)=↑b := finite v (f.signs hz).2
  have ht := congrArg v f.product
  rw [v.map_mul,v.map_mul,v.map_mul,hc,h2,ha,hb,valpow v (hv _ hz),← WithTop.coe_add,
    ← WithTop.coe_add,← WithTop.coe_add,WithTop.coe_eq_coe] at ht
  norm_num only [Nat.cast_ofNat,add_zero] at ht
  change a+b=1+3*(k:ℝ) at ht
  have hab : v ((1+f.r)+(1-f.r))=↑(1:ℝ) := by rw [show (1+f.r)+(1-f.r)=2 by ring,h2]
  rcases lt_trichotomy a b with e|e|e
  · have he' : v (1+f.r) < v (1-f.r) := by rw [ha,hb,WithTop.coe_lt_coe];exact e
    rw [v.map_add_eq_of_lt_left he',ha,WithTop.coe_eq_coe] at hab
    have h : 0<k := by exact_mod_cast (show 0<(k:ℝ) by linarith)
    exact Or.inr ⟨h,Or.inl ⟨hab,by linarith⟩⟩
  · have h := v.map_add (1+f.r) (1-f.r)
    rw [ha,hb,hab,e,min_self,WithTop.coe_le_coe] at h
    have hk : k=0 := by
      by_contra he'
      have h1 : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
      linarith
    rw [hk,Nat.cast_zero] at ht
    exact Or.inl ⟨hk,by linarith,by linarith⟩
  · have he' : v (1-f.r)<v (1+f.r) := by rw [ha,hb,WithTop.coe_lt_coe];exact e
    rw [v.map_add_eq_of_lt_right he',hb,WithTop.coe_eq_coe] at hab
    have h : 0<k := by exact_mod_cast (show 0<(k:ℝ) by linarith)
    exact Or.inr ⟨h,Or.inr ⟨hab,by linarith⟩⟩

def credit (q c : ℕ) : ℝ := if q=2 then (if c=0 then 1/6 else 1/3) else 0

theorem zzero (z : ℕ) : (z^6).factorization 2 = 0 ↔ z.factorization 2=0 := by
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  omega

theorem row_bound (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v q) :
    ↑(credit q ((z^6).factorization q)-ord v (C x z f.ι)/6) ≤ f.valrow v := by
  have hz := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  have ha := finite v (f.signs hz).1
  have hb := finite v (f.signs hz).2
  have hl := val_root (by decide : 0<3)
    (show v (f.l^3)=↑(ord v (1+f.r)) by rw [f.hl,ha])
  have hm := val_root (by decide : 0<3)
    (show v (f.m^3)=↑(ord v (1-f.r)) by rw [f.hm,hb])
  apply le_trans _ (f.valrow_le v hl hm)
  rw [WithTop.coe_le_coe]
  norm_num only [Nat.cast_ofNat]
  by_cases h : q=2
  · subst q
    rw [(units_BC hp he f.hi hv (Sums.six_orders hp he).1).2]
    simp only [credit,ite_true,zzero]
    rcases dyadic_sides hp he f hv with ⟨hk,e,g⟩|⟨hk,e⟩
    · norm_num [hk,e,g]
    · have h1 : 1≤(z.factorization 2:ℝ) := by exact_mod_cast hk
      rw [ite_eq_right hk.ne']
      rcases e with ⟨e,g⟩|⟨e,g⟩ <;> apply le_min <;> linarith
  · simp only [credit,h,ite_false]
    let t := -ord v (C x z f.ι)/2
    obtain ⟨hl',hm'⟩ := order_nonneg hp he f.hi hv
    have hr : ↑t ≤ v f.r := by
      rw [val_r hp he f v,WithTop.coe_le_coe];dsimp [t];linarith
    have h1 : ↑t ≤ v 1 := by
      rw [v.map_one,← WithTop.coe_zero,WithTop.coe_le_coe];dsimp [t];linarith
    have h2 := v.map_le_add h1 hr
    have h3 := v.map_le_sub h1 hr
    rw [ha,WithTop.coe_le_coe] at h2
    rw [hb,WithTop.coe_le_coe] at h3
    dsimp [t] at h2 h3
    apply le_min <;> linarith

end FC.Fibre.Gauss
#print axioms FC.Fibre.Gauss.dyadic_sides
#print axioms FC.Fibre.Gauss.row_bound
