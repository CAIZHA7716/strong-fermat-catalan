import Integrate

/-! Zero flag weight at a finite place. The sole analytic data are the
common-column lower bounds at a base frequency and integrability.
Orders and total masses come from the actual Gain profiles. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FC.Zero
open Gain Real MeasureTheory Set

def orderAt (P : Profile) (z : ℝ) : ℕ :=
  (P.map fun I =>
    if (I.1:ℝ) ≤ z ∧ z < (I.2.1:ℝ) then (if I.2.2 then 2 else 1) else 0).sum

def isolated (c d : ℝ) (i : ℕ) : ℝ :=
  if i=2 then I₂ c d 0 1 else if i=1 then I₁ c 0 1 else 0

/-- Specialization of the pair (2,1) at weight zero. -/
def J (p c d : ℝ) : ℝ :=
  min (c/p) (min (d+1/p) (min (2/p) (d+(c+1)/p)))

/-- Specialization of the pair (2,2) at weight zero. -/
def off (p d : ℝ) : ℝ := min 0 ((2+(p+1)*d)/p)

/-- At most three slots. The first two can be paired, in which
case the third remains isolated. The upper weight is already in
J and off. No assumption about reversing the reading order. -/
structure Bounds (p c d : ℝ) (i j k : ℕ) (y : ℝ) : Prop where
  separate : isolated c d i + isolated c d j/p + isolated c d k/p^2 ≤ y
  pair21 : i=2 → j=1 → J p c d + isolated c d k/p^2 ≤ y
  pair22 : i=2 → j=2 → d≤0 → off p d + isolated c d k/p^2 ≤ y

structure Spectrum (P : Profile) (p c d : ℝ) where
  values : ℝ → ℝ
  integrable : IntervalIntegrable (fun u => values u/u^2) volume 1 p
  pivot : ∀ u, 1 ≤ u → u < p →
    Bounds p c d (orderAt P u) (orderAt P (p*u)) (orderAt P (p^2*u)) (values u)

variable {P : Profile} {p c d g h : ℝ}

def raw (s : Spectrum P p c d) (a b : ℝ) :=
  ∫ u in a..b, s.values u/u^2

/-- No finite height adjustment is included. The comparison theorem
must supply a spectrum; this definition by itself does not assert one. -/
def Valid (P : Profile) (p c d g : ℝ) :=
  0≤c ∧ d≤c ∧ 0<(mass P:ℝ) ∧
  ∃ s : Spectrum P p c d, raw s 1 p / (mass P:ℝ) ≤ g

theorem subint (s : Spectrum P p c d) {a b : ℝ} (ha : 1≤a) (hab : a≤b) (hb : b≤p) :
    IntervalIntegrable (fun u => s.values u/u^2) volume a b := by
  apply s.integrable.mono_set
  rw [uIcc_of_le hab,uIcc_of_le ((ha.trans hab).trans hb)]
  exact Icc_subset_Icc ha hb

theorem add (s : Spectrum P p c d) {a b t : ℝ}
    (ha : 1≤a) (hab : a≤b) (hbt : b≤t) (ht : t≤p) :
    raw s a b + raw s b t = raw s a t :=
  intervalIntegral.integral_add_adjacent_intervals
    (subint s ha hab (hbt.trans ht)) (subint s (ha.trans hab) hbt ht)

theorem part (s : Spectrum P p c d) {a b L : ℝ} (ha : 1≤a) (hab : a≤b) (hb : b≤p)
    (h : ∀ u, a<u → u<b → L≤s.values u) :
    L*(1/a-1/b) ≤ raw s a b := by
  have h0 : 0<a := lt_of_lt_of_le zero_lt_one ha
  have he := int_affine h0 hab 0 L
  simp only [zero_mul,zero_add] at he
  rw [← he]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hab
    (weighted_int (f:=fun _ => L) h0 hab continuous_const) (subint s ha hab hb)
  intro u hu
  exact div_le_div_of_nonneg_right (h u hu.1 hu.2) (sq_nonneg _)

def Slots (P : Profile) (p a b : ℝ) (i j k : ℕ) :=
  ∀ u, a<u → u<b →
    orderAt P u=i ∧ orderAt P (p*u)=j ∧ orderAt P (p^2*u)=k

theorem segment (s : Spectrum P p c d) {a b L : ℝ} {i j k : ℕ}
    (ha : 1≤a) (hab : a≤b) (hb : b≤p) (slots : Slots P p a b i j k)
    (h : ∀ y, Bounds p c d i j k y → L≤y) :
    L*(1/a-1/b) ≤ raw s a b := by
  apply part s ha hab hb
  intro u hu hv
  obtain ⟨h1,h2,h3⟩ := slots u hu hv
  have hy := s.pivot u (ha.trans hu.le) (hv.trans_le hb)
  rw [h1,h2,h3] at hy
  exact h _ hy

theorem iso0 (c d : ℝ) : isolated c d 0=0 := by simp [isolated]
theorem iso1 (h : 0≤c) (d : ℝ) : isolated c d 1=0 := by
  simp [isolated,I₁,min_eq_left h]
theorem iso2 (h : 0≤c) (hd : d≤0) : isolated c d 2=d := by
  have hc : d≤2*c := by linarith
  simp [isolated,I₂,min_eq_left hc,min_eq_right hd]

theorem J_zero (hp : 0<p) (d : ℝ) :
    J p 0 d = min 0 (d+1/p) := by
  have ht : 0≤2/p := by positivity
  unfold J
  rw [zero_div,zero_add,min_left_comm (d+1/p),← min_assoc 0,
    min_eq_left ht,min_self]

theorem s22 {y : ℝ} (hh : 0≤h) (q : Bounds p 0 (-h) 2 2 0 y) :
    off p (-h) ≤ y := by
  simpa only [iso0,zero_div,add_zero] using q.pair22 rfl rfl (neg_nonpos.mpr hh)

theorem s21 {y : ℝ} {k : ℕ} (hk : k≤1) (q : Bounds p c d 2 1 k y) (hc : 0≤c) :
    J p c d ≤ y := by
  have h₀ : isolated c d k=0 := by
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · exact iso0 _ _
    · exact iso1 hc _
  simpa only [h₀,zero_div,add_zero] using q.pair21 rfl rfl

theorem s20 {y : ℝ} (hh : 0≤h) (q : Bounds p 0 (-h) 2 0 0 y) :
    -h ≤ y := by
  simpa only [iso2 le_rfl (neg_nonpos.mpr hh),iso0,zero_div,add_zero] using q.separate

theorem s12 {y : ℝ} (hh : 0≤h) (q : Bounds p 0 (-h) 1 2 0 y) :
    -h/p ≤ y := by
  simpa only [iso2 le_rfl (neg_nonpos.mpr hh),iso1 le_rfl,iso0,zero_div,add_zero,zero_add]
    using q.separate

theorem s1 {y : ℝ} {j : ℕ} (hj : j≤1) (q : Bounds p 0 d 1 j 0 y) : 0≤y := by
  have h₀ : isolated 0 d j=0 := by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact iso0 _ _
    · exact iso1 le_rfl _
  simpa only [h₀,iso1 le_rfl,iso0,zero_div,add_zero] using q.separate

theorem no_loss (hp : 2≤p) (v : Valid P p 0 0 g) : 0≤g := by
  obtain ⟨_,_,hm,s,hs⟩ := v
  apply le_trans _ hs
  apply div_nonneg _ hm.le
  have hi (n : ℕ) : isolated 0 0 n=0 := by simp [isolated,I₁,I₂]
  have h := part s (a:=1) (b:=p) (L:=0) le_rfl (by linarith) le_rfl
    (fun u hu hv => by simpa only [hi,zero_div,add_zero] using (s.pivot u hu.le hv).separate)
  simpa only [zero_mul] using h

/-- Support is right-open. At 2 even the endpoint 4 is absent on
all four profiles of right endpoint at most 4. -/
theorem cutoff4 {z : ℝ} (hz : 4 ≤ z) :
    orderAt f z=0 ∧ orderAt w z=0 ∧ orderAt d4 z=0 ∧ orderAt f3 z=0 := by
  norm_num [orderAt,f,w,d4,f3]
  grind

theorem cutoff5 {z : ℝ} (hz : 5 ≤ z) : orderAt d5 z=0 := by
  norm_num [orderAt,d5]
  grind

theorem no_later {u : ℝ} {k : ℕ} (hp : 2≤p) (hu : 1≤u) (hk : 2≤k) :
    orderAt f (p^k*u)=0 ∧ orderAt w (p^k*u)=0 ∧ orderAt d4 (p^k*u)=0 ∧
    orderAt f3 (p^k*u)=0 ∧ (3≤k → orderAt d5 (p^k*u)=0) := by
  have hn (n : ℕ) (h : n≤k) : (2:ℝ)^n ≤ p^k*u := by
    apply (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hp n).trans
    apply (pow_le_pow_right₀ (by linarith : 1≤p) h).trans
    exact le_mul_of_one_le_right (pow_nonneg (by linarith) _) hu
  obtain ⟨a,b,c,d⟩ := cutoff4 (show 4≤p^k*u by linarith only [hn 2 hk])
  exact ⟨a,b,c,d,fun h => cutoff5 (show 5≤p^k*u by linarith only [hn 3 h])⟩

theorem mass_f : (mass f:ℝ)=3/2 := by norm_num [f,mass]
theorem mass_w : (mass w:ℝ)=5/4 := by norm_num [w,mass]
theorem mass_d4 : (mass d4:ℝ)=5/4 := by norm_num [d4,mass]
theorem mass_d5 : (mass d5:ℝ)=13/10 := by norm_num [d5,mass]
theorem mass_f3 : (mass f3:ℝ)=4/3 := by norm_num [f3,mass]

theorem j_h (hp : 0<p) (h : ℝ) : J p 0 (-h) = -h + min h (1/p) := by
  rw [J_zero hp]
  simp only [min_def]
  split_ifs <;> linarith

theorem off2 (h : ℝ) : off 2 (-h)= -(max 0 (3*h-2))/2 := by
  simp only [off,min_def,max_def]
  split_ifs <;> linarith

theorem off3 (h : ℝ) : off 3 (-h)= -2*max 0 (2*h-1)/3 := by
  simp only [off,min_def,max_def]
  split_ifs <;> linarith

theorem combine₁ (s : Spectrum P p c d) {x : ℝ}
    (h : x ≤ raw s 1 p) (hs : raw s 1 p/(mass P:ℝ) ≤ g) (hm : 0<(mass P:ℝ)) :
    x/(mass P:ℝ) ≤ g :=
  (div_le_div_of_nonneg_right h hm.le).trans hs

theorem combine₂ (s : Spectrum P p c d) {x y a : ℝ}
    (ha : 1≤a) (hb : a≤p)
    (hx : x ≤ raw s 1 a) (hy : y ≤ raw s a p)
    (hs : raw s 1 p/(mass P:ℝ) ≤ g) (hm : 0<(mass P:ℝ)) :
    (x+y)/(mass P:ℝ) ≤ g := by
  have h := add_le_add hx hy
  rw [add s le_rfl ha hb le_rfl] at h
  exact combine₁ s h hs hm

theorem combine₃ (s : Spectrum P p c d) {x y z a b : ℝ}
    (ha : 1≤a) (hb : a≤b) (hc : b≤p)
    (hx : x ≤ raw s 1 a) (hy : y ≤ raw s a b) (hz : z ≤ raw s b p)
    (hs : raw s 1 p/(mass P:ℝ) ≤ g) (hm : 0<(mass P:ℝ)) :
    (x+y+z)/(mass P:ℝ) ≤ g := by
  have h := add_le_add hx hy
  rw [add s le_rfl ha hb hc] at h
  exact combine₂ s (ha.trans hb) hc h hz hs hm

end FC.Zero
#print axioms FC.Zero.segment
#print axioms FC.Zero.no_later
#print axioms FC.Zero.no_loss
