import Right
import Witness

namespace SFC3.Signs

def Coeff.real (j : Coeff ℤ) : Coeff ℝ := ⟨j.a,j.b,j.c,j.d⟩

theorem cast_changes (p : ℤ) (xs : List ℤ) :
    changes (p:ℝ) (xs.map (fun (z:ℤ) => (z:ℝ))) = changes p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons z zs ih =>
    have he : (p:ℝ)*z < 0 ↔ p*z < 0 := by norm_cast
    simp only [List.map_cons,changes,Int.cast_eq_zero,he,ih]

theorem cast_right (j : Coeff ℤ) (u v : ℤ) (n : ℕ) :
    right j.real u v n = right j u v n := by
  have ht : value j.real u v = ((value j u v:ℤ):ℝ) := by simp [value,Coeff.real]
  have hv : vals j.real u v = (vals j u v).map (fun (x:ℤ) => (x:ℝ)) := by
    simp [vals,Coeff.real,value]
  have hc := cast_changes 0 (vals j u v)
  rw [Int.cast_zero] at hc
  have hs : j.real.a*((value j u v:ℤ):ℝ) < 0 ↔ j.a*value j u v < 0 := by
    change (j.a:ℝ)*((value j u v:ℤ):ℝ) < 0 ↔ _
    norm_cast
  simp only [right,ht,hv,hc,hs,Int.cast_eq_zero]

variable {j : Coeff ℤ} {l : List ℝ} {v p q w : ℤ} {i : ℕ}

theorem right_int (h : Roots j.real l) (u : ℤ) (hv : 0 < v) :
    right j u v l.length = (above l ((u:ℝ)/v),equal l ((u:ℝ)/v)) := by
  rw [← cast_right]
  exact h.right_eq u (by exact_mod_cast hv)

def bracket (j : Coeff ℤ) (i : ℕ) (p q w : ℤ) (n : ℕ) : Prop :=
  let left := right j (w*p-1) (w*q) n
  n-i ≤ left.1 + left.2 ∧ (right j (w*p+1) (w*q) n).1 < n-i

theorem endpoints {α p q w : ℝ} (hw : 0 < w) (hq : 0 < q) :
    ((w*p-1)/(w*q) ≤ α ∧ α ≤ (w*p+1)/(w*q)) ↔ w*|q*α-p| ≤ 1 := by
  rw [div_le_iff₀ (mul_pos hw hq),le_div_iff₀ (mul_pos hw hq),
    ← abs_of_pos hw,← abs_mul,abs_le,abs_of_pos hw]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith only [hl,hu]

theorem bracket_iff (h : Roots j.real l) (hi : i < l.length)
    (hw : 0 < w) (hq : 0 < q) :
    bracket j i p q w l.length ↔ (w:ℝ)*|(q:ℝ)*l[i]-p| ≤ 1 := by
  unfold bracket
  rw [right_int h _ (mul_pos hw hq),right_int h _ (mul_pos hw hq)]
  simp only [lower_rank h.ordered i hi,upper_rank h.ordered i hi]
  push_cast
  exact endpoints (by exact_mod_cast hw) (by exact_mod_cast hq)

theorem witness_iff (h : Roots j.real l) (hi : i < l.length) {r : ℤ} (hr : 0 < r) :
    (0 < q ∧ q ≤ 2*r ∧ bracket j i p q (2*r) l.length) ↔
      Bands.Witness l[i] (r:ℝ) p q := by
  have hw : 0 < 2*r := by omega
  constructor
  · rintro ⟨hq,hb,he⟩
    have ht := (bracket_iff h hi hw hq).mp he
    push_cast at ht
    exact ⟨hq,by exact_mod_cast hb,ht⟩
  · intro hz
    refine ⟨hz.pos,by exact_mod_cast hz.bound,(bracket_iff h hi hw hz.pos).mpr ?_⟩
    push_cast
    exact hz.err

theorem recover (h : Roots j.real l) (hi : i < l.length) {r x y : ℤ} {K s : ℝ}
    (band : Bands.Interval K s r) (hs : s ≤ (y:ℝ)) (hr : y ≤ r)
    (hc : Int.gcd x y = 1) (hx : 2*K*(y:ℝ)^3*|(x:ℝ)/y-l[i]| < 1)
    (hq : 0 < q) (hb : q ≤ 2*r) (hp : Int.gcd p q = 1)
    (ok : bracket j i p q (2*r) l.length) :
    x = p ∧ y = q ∧ s ≤ (q:ℝ) ∧ q ≤ r := by
  have hu : (y:ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0:ℝ) < r := zero_lt_one.trans_le (band.lower.trans (hs.trans hu))
  have hw := (witness_iff (p := p) h hi (by exact_mod_cast hpos : 0 < r)).mp ⟨hq,hb,ok⟩
  obtain ⟨ex,ey⟩ := Bands.witness_eq band hs hu hw hx hc hp
  exact ⟨ex,ey,ey ▸ hs,ey ▸ hr⟩

/-- A checked row for every index suffices. The denominator filter retains the
    recovered pair even when the root used by the approximation is unknown. -/
theorem verify_band (h : Roots j.real l) {s r x y : ℤ} {K : ℝ}
    (band : Bands.Interval K s r) (hs : s ≤ y) (hr : y ≤ r) (hc : Int.gcd x y = 1)
    (rows : Fin l.length → ℤ × ℤ)
    (ok : ∀ i, 0 < (rows i).2 ∧ (rows i).2 ≤ 2*r ∧ Int.gcd (rows i).1 (rows i).2 = 1 ∧
      bracket j i.val (rows i).1 (rows i).2 (2*r) l.length)
    (near : ∃ α : ℝ, eval j.real α = 0 ∧ 2*K*(y:ℝ)^3*|(x:ℝ)/y-α| < 1) :
    ∃ i, rows i = (x,y) ∧ s ≤ (rows i).2 ∧ (rows i).2 ≤ r := by
  obtain ⟨α,he,hn⟩ := near
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ((h.complete α).mp he)
  obtain ⟨hp,hb,hg,hj⟩ := ok i
  have hl : (s:ℝ) ≤ y := by exact_mod_cast hs
  obtain ⟨ex,ey,_,_⟩ := recover h i.isLt band hl hr hc hn hp hb hg hj
  exact ⟨i,Prod.ext ex.symm ey.symm,by rwa [← ey],by rwa [← ey]⟩

end SFC3.Signs
