import GaussianBridgeFlag
import Jet

/-! Small-prime calculations for the Gaussian D-cover. Only the
first-coefficient laws in Jet.Lift are used. The target field E need
not be the field in which the homogeneous row is defined. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.Gauss
open Jet

namespace Jets
variable {K E : Type} [Field K] [Field E] {v : Gauss.Val K}
  {j : Lift v E} {a b : K} {h : ℝ} {q : ℕ}

theorem one (v : Gauss.Val K) : Eqv v 1 0 := v.map_one
theorem zero (v : Gauss.Val K) : Ge v 0 0 := by unfold Ge;rw [v.map_zero];exact le_top

theorem d0 (j : Lift v E) : Diff j 0 0 := by
  unfold Diff
  rw [map_zero,zero_mul]
  exact zero _

theorem d1 (j : Lift v E) : Diff j 1 0 := by simpa using (log_one j).diff (one v).ge

theorem dneg (da : Diff j a h) (ha : Ge v a 0) (hh : h≤0) :
    Diff j (-a) h := by
  rw [← zero_sub]
  exact ((d0 j).down hh).sub da (zero v) ha hh

theorem dadd (da : Diff j a h) (db : Diff j b h)
    (ha : Ge v a 0) (hb : Ge v b 0) (hh : h≤0) : Diff j (a+b) h := by
  rw [← sub_neg_eq_add]
  exact da.sub (dneg db hb hh) ha (by unfold Ge;rw [v.map_neg];exact hb) hh

theorem dmul (da : Diff j a h) (db : Diff j b h)
    (ha : Ge v a 0) (hb : Ge v b 0) (hh : h≤0) : Diff j (a*b) h := by
  by_cases h0 : a=0
  · rw [h0,zero_mul]; exact (d0 j).down hh
  by_cases h1 : b=0
  · rw [h1,mul_zero];exact (d0 j).down hh
  have hab : Ge v (a*b) 0 := (ha.mul hb).down (by norm_num)
  have he := ((hab.map j).mul (j.logMul a b h0 h1)).down (by linarith : h≤0+0)
  have ha' := ((hb.map j).mul da).down (by linarith : h≤0+h)
  have hb' := ((ha.map j).mul db).down (by linarith : h≤0+h)
  unfold Diff
  convert (he.add ha').add hb' using 1
  rw [map_mul]
  ring

theorem ddiv (da : Diff j a h) (db : Diff j b h)
    (ha : Ge v a 0) (hb : Eqv v b 0) (hh : h≤0) : Diff j (a/b) h := by
  have hi : Eqv v b⁻¹ 0 := by simpa using hb.inv
  have hlog : Log j b h := by simpa using db.log hb
  have hd : Diff j b⁻¹ h := by simpa using (hlog.inv hb.ne hh).diff hi.ge
  rw [div_eq_mul_inv]
  exact dmul da hd ha hi.ge hh

theorem ge_div (ha : Ge v a 0) (hb : Eqv v b 0) : Ge v (a/b) 0 := by
  rw [div_eq_mul_inv]
  simpa using ha.mul hb.inv.ge

theorem neg1 (v : Gauss.Val K) : Eqv v (-1) 0 := by
  unfold Eqv; rw [v.map_neg,v.map_one];rfl

theorem log_neg1 (j : Lift v E) : Log j (-1) 0 := by
  simpa using (dneg (d1 j) (one v).ge le_rfl).log (neg1 v)

theorem nge (hv : At v q) (a : ℕ) : Ge v (a:K) 0 := by
  rcases a.eq_zero_or_pos with h|h
  · rw [h,Nat.cast_zero];exact zero v
  · unfold Ge
    rw [hv a h,WithTop.coe_le_coe]
    positivity

theorem ndiff (j : Lift v E) (hv : At v q) (a : ℕ) : Diff j (a:K) 0 := by
  induction a with
  | zero => rw [Nat.cast_zero];exact d0 j
  | succ a ih =>
    rw [Nat.cast_succ]
    exact dadd ih (d1 j) (nge hv _) (one v).ge le_rfl

theorem nlog (j : Lift v E) (hv : At v q) (hq : Nat.Prime q) (a : ℕ) (ha : 0<a) :
    Log j (a:K) (-1) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases h : q∣a
    · have hq' : Eqv v (q:K) 1 := by
        unfold Eqv
        rw [hv q hq.pos,hq.factorization,Finsupp.single_apply,ite_eq_left rfl,Nat.cast_one]
      have h₁ : Log j (q:K) (-1) := by simpa using (ndiff j hv q).log hq'
      have hp := Nat.div_pos (Nat.le_of_dvd ha h) hq.pos
      have h₂ :=ih (a/q) (Nat.div_lt_self ha hq.one_lt) hp
      have hn : Eqv v ((a/q:ℕ):K) (((a/q).factorization q):ℝ) := hv _ hp
      have he := h₁.mul h₂ hq'.ne hn.ne (by norm_num)
      rwa [← Nat.cast_mul,Nat.mul_div_cancel' h] at he
    · have hm : Eqv v (a:K) 0 := by
        unfold Eqv
        rw [hv a ha,Nat.factorization_eq_zero_of_not_dvd h,Nat.cast_zero]
      exact ((ndiff j hv a).log hm).down (by norm_num)

theorem logA (j : Lift v E) (hv : At v q) (hq : Nat.Prime q)
    {z : ℕ} (hz : 0<z) : Log j (2*(z:K)^3) (-1) := by
  have hh := nlog j hv hq (2*z^3) (by positivity)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hh
  exact hh

theorem term_data {ι : K} (hi : ι^2= -1) {d : ℝ} (h2 : Eqv v 2 d) (hd : 0≤d)
    (j : Lift v E) (hv : At v q) (x z : ℕ) :
    Diff j (B x z ι) (-d) ∧ Diff j (C x z ι) (-d) := by
  have hι : Eqv v ι 0 := val_i v hi
  have hs : Log j (ι^2) 0 := by rw [hi];exact log_neg1 j
  have h2' : Eqv v ((2:ℕ):K) d := by simpa using h2
  have hu : Diff j ι (-d) := by simpa using (hs.root hι.ne h2' le_rfl).diff hι.ge
  have hh : -d≤0 := by linarith
  have hx := dmul hu ((ndiff j hv x).down hh) hι.ge (nge hv _) hh
  have hi' : Ge v (ι*x) 0 := by simpa using hι.ge.mul (nge hv x)
  have hz : Ge v ((z:K)^3) 0 := by rw [← Nat.cast_pow];exact nge hv _
  have hdz : Diff j ((z:K)^3) (-d) := by rw [← Nat.cast_pow];exact (ndiff j hv _).down hh
  exact ⟨dadd hdz hx hz hi' hh,hdz.sub hx hz hi' hh⟩

end Jets

variable {K : Type} [Field K] {x z : ℕ}

def Frame.flip (f : Frame K x z) : Frame K x z where
  ι := f.ι
  ζ := f.ζ^2
  r := -f.r
  l := f.m
  m := f.l
  hi := f.hi
  hz := by linear_combination (f.ζ^2-f.ζ+1)*f.hz
  hf := by rw [neg_sq];exact f.hf
  hl := by rw [f.hm,sub_eq_add_neg]
  hm := by rw [f.hl,sub_neg_eq_add]

def Frame.X (f : Frame K x z) := f.m-f.l
def Frame.Y (f : Frame K x z) := f.ζ*f.m-f.ζ^2*f.l

theorem Frame.flip_X (f : Frame K x z) : f.flip.X= -f.X := by
  unfold Frame.X Frame.flip;dsimp;ring
theorem Frame.flip_Y (f : Frame K x z) : f.flip.Y= -f.Y := by
  have he : (f.ζ^2)^2=f.ζ := by linear_combination (f.ζ^2-f.ζ)*f.hz
  dsimp only [Frame.Y,Frame.flip]
  rw [he];ring

def Chart (f : Frame K x z) (v : Gauss.Val K) (h : ℝ) :=
  ∃ s : K, Ge v s 0 ∧
    ((f.X≠0 ∧ s*f.X=f.Y) ∨ (f.Y≠0 ∧ s*f.Y=f.X)) ∧
    ∀ {E : Type} [Field E] (j : Lift v E), Diff j s (-h)

theorem chart_flip {v : Gauss.Val K} {h : ℝ} (f : Frame K x z)
    (hf : Chart f.flip v h) : Chart f v h := by
  obtain ⟨s,hs,hc,hd⟩ := hf
  exact ⟨s,hs,by simpa only [Frame.flip_X,Frame.flip_Y,neg_ne_zero,mul_neg,neg_inj] using hc,hd⟩

def Frame.a (f : Frame K x z) := 1-f.U
def Frame.b (f : Frame K x z) := f.ζ-f.ζ^2*f.U

theorem Frame.X_eq (f : Frame K x z) (hz : 0<z) [CharZero K] : f.X=f.m*f.a := by
  have hm : f.m≠0 := by
    intro e
    have ht := f.hm
    rw [e,zero_pow (by decide)] at ht
    exact (f.signs hz).2 ht.symm
  rw [Frame.X,Frame.a,Frame.U]
  field_simp

theorem Frame.Y_eq (f : Frame K x z) (hz : 0<z) [CharZero K] : f.Y=f.m*f.b := by
  have hm : f.m≠0 := by
    intro e
    have ht := f.hm
    rw [e,zero_pow (by decide)] at ht
    exact (f.signs hz).2 ht.symm
  rw [Frame.Y,Frame.b,Frame.U]
  field_simp

theorem Frame.m_ne (f : Frame K x z) (hz : 0<z) [CharZero K] : f.m≠0 := by
  intro e
  have ht := f.hm
  rw [e,zero_pow (by decide)] at ht
  exact (f.signs hz).2 ht.symm

theorem Frame.U_ne (f : Frame K x z) (hz : 0<z) [CharZero K] : f.U≠0 := by
  intro e
  have ht := f.eqn hz
  rw [e,zero_pow (by decide),zero_mul] at ht
  exact (f.signs hz).1 ht.symm

end FC.Fibre.Gauss
#print axioms FC.Fibre.Gauss.Jets.nlog
#print axioms FC.Fibre.Gauss.Jets.term_data
