import Classification
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Basic statements, cover identities, and the bridge to the public Beal comparator. -/
set_option autoImplicit false
namespace FC
open Real

theorem prime_iff (p : ℕ) : Prime p ↔ p.Prime := Nat.prime_def_lt'.symm

/-- Precisely the proposition in the OpenAI comparator, independent of its proof. -/
def BealStatement : Prop := ∀ {A B C x y z : ℕ},
  A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A,B,C} id

private theorem contradictBeal (h : BealStatement) {a b c i j k : ℕ}
    (ha : 0 < a^i) (hb : 0 < b^j) (hc : 0 < c^k)
    (hi : 3 ≤ i) (hj : 3 ≤ j) (hk : 3 ≤ k)
    (hg : (a^i).gcd (b^j) = 1) (he : a^i+b^j=c^k) : False := by
  have pos {x n : ℕ} (hn : 3 ≤ n) (hu : 0 < x^n) : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : n ≠ 0)] at hu
    omega
  let d := Finset.gcd {a,b,c} id
  have hd : 1 < d := h (pos hi ha) (pos hj hb) (pos hk hc) hi hj hk he
  have da : d ∣ a := Finset.gcd_dvd (f:=id) (s:={a,b,c}) (b:=a) (by simp)
  have db : d ∣ b := Finset.gcd_dvd (f:=id) (s:={a,b,c}) (b:=b) (by simp)
  have hl := Nat.dvd_gcd (da.trans (dvd_pow_self a (n:=i) (by omega)))
    (db.trans (dvd_pow_self b (n:=j) (by omega)))
  rw [hg] at hl
  have := Nat.eq_one_of_dvd_one hl
  omega

theorem beal_covers (h : BealStatement) (i j k : ℕ) (hi : 3 ≤ i) (hj : 3 ≤ j)
    (hk : 3 ≤ k) : Excludes i j k := by
  intro a b c hp
  obtain ⟨ha,hb,hc,hab,hac,hbc,he|he|he⟩ := hp
  · exact contradictBeal h ha hb hc hi hj hk hab he
  · exact contradictBeal h ha hc hb hi hk hj hac he
  · exact contradictBeal h hb hc ha hj hk hi hbc he

/-- The three-base gcd convention agrees with the two-power convention. -/
theorem primitive_equiv {x y z i j k : ℕ} (hi : 0 < i) (hj : 0 < j)
    (he : x^i+y^j=z^k) :
    (x^i).gcd (y^j) = 1 ↔ (x.gcd y).gcd z = 1 := by
  rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_pow_left_iff hi,
    Nat.coprime_pow_right_iff hj, Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro hg
    simp [hg]
  · intro hg
    apply Nat.coprime_iff_gcd_eq_one.mp
    apply Nat.coprime_of_dvd'
    intro p pp px py
    have pz : p ∣ z^k := he ▸ (dvd_add (px.trans (dvd_pow_self x hi.ne'))
                                          (py.trans (dvd_pow_self y hj.ne')))
    exact hg ▸ Nat.dvd_gcd (Nat.dvd_gcd px py) (pp.dvd_of_dvd_pow pz)

theorem hyper_iff {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    Hyper i j k ↔ 1/(i:ℚ)+1/(j:ℚ)+1/(k:ℚ) < 1 := by
  have h1 : (0:ℚ) < i := by exact_mod_cast hi
  have h2 : (0:ℚ) < j := by exact_mod_cast hj
  have h3 : (0:ℚ) < k := by exact_mod_cast hk
  have c : Hyper i j k ↔ (i:ℚ)*j+(i:ℚ)*k+(j:ℚ)*k < (i:ℚ)*j*k := by
    unfold Hyper
    norm_cast
  rw [c]
  field_simp
  constructor <;> intro <;> linarith

/-- The cleared-denominator identity for the twelve-point cover. -/
theorem twelve_identity {K : Type*} [CommRing K] (U : K) :
    (U^6+1)^2 = (U^6-1)^2 + 4*U^6 := by ring

theorem twelve_parameters {K : Type*} [CommRing K] {s t U : K}
    (hs : s^2-t^2=1) (hu : U^3=s+t) :
    (U^6-1)^2 = 4*U^6*t^2 ∧ (U^6+1)^2=4*U^6*s^2 := by
  have h1 : U^6-1=2*U^3*t := by
    rw [show U^6=(U^3)^2 by ring, hu]
    calc
      _ = 2*(s+t)*t + (s^2-t^2-1) := by ring
      _ = _ := by rw [hs]; ring
  have h2 : U^6+1=2*U^3*s := by
    rw [show U^6=(U^3)^2 by ring, hu]
    calc
      _ = 2*(s+t)*s - (s^2-t^2-1) := by ring
      _ = _ := by rw [hs]; ring
  rw [h1,h2]
  constructor <;> ring

/-- The cleared-denominator identity for the twenty-four-point cover. -/
theorem twentyfour_identity {K : Type*} [CommRing K] (W : K) :
    (W-1)*(9-W)^3 + (W^2+18*W-27)^2 = 64*W^3 := by ring

theorem twentyfour_expansion {K : Type*} [CommRing K] (U : K) :
    (U^6-1)*(9-U^6)^3 = -(U^24) + 28*U^18 - 270*U^12 + 972*U^6 - 729 := by ring

theorem reciprocal_factor {K : Type*} [CommRing K] (W : K) :
    (W-1)*(9-W)^3 - W^2*(1-W)*(9*W-1)^3 =
      (W^2-1)*(27*(W^2+1)-46*W)*(27*(W^2+1)+10*W) := by ring

theorem dyadic_eta {K : Type*} [CommRing K] (T : K) :
    T^4+8*T^3+18*T^2-27 = (T-1)*(T+3)^3 := by ring

theorem dyadic_expansion {K : Type*} [CommRing K] (q : K) :
    (1+q)^4+18*(1+q)^2-27 = -8+40*q+24*q^2+4*q^3+q^4 := by ring

def mx (a b c : ℕ) := max a (max b c)
noncomputable def lg (m : ℕ) := Real.log (m:ℝ)
noncomputable def ht (a b c : ℕ) := lg (mx a b c)
def Box (n a b c : ℕ) : Prop := mx a b c < 2^n

theorem mxpos {a b c : ℕ} (hp : Primitive a b c) : 0 < mx a b c := by
  have h := hp.1
  unfold mx
  omega

theorem ht_bound {n a b c : ℕ} (hp : Primitive a b c)
    (h : ht a b c < (n:ℝ)*Real.log 2) : Box n a b c := by
  have hm : (0:ℝ) < mx a b c := by exact_mod_cast mxpos hp
  unfold ht lg at h
  rw [← Real.log_pow] at h
  have h' := (Real.log_lt_log_iff hm (by positivity : (0:ℝ)<(2:ℝ)^n)).mp h
  unfold Box
  exact_mod_cast h'

theorem half_log {a b c u : ℕ} (hp : Primitive a b c) (h : mx a b c ≤ 2*u) :
    ht a b c ≤ lg u + Real.log 2 := by
  have h0 := mxpos hp
  have hu : 0 < u := by omega
  have h' : (mx a b c:ℝ) ≤ 2*(u:ℝ) := by exact_mod_cast h
  have hh := Real.log_le_log (by exact_mod_cast h0) h'
  rw [Real.log_mul (by norm_num) (by positivity)] at hh
  unfold ht lg
  linarith only [hh]

end FC
#print axioms FC.beal_covers
#print axioms FC.primitive_equiv
#print axioms FC.hyper_iff
#print axioms FC.twentyfour_identity
