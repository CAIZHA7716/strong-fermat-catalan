import Joint13Pair

/-! Transport on a lower double kernel.  For the third slot we
regard the first Frobenius image as the input to an adjacent pair.
No inverse Frobenius and no change of the reading order are needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Thirteen.Zone
open Jet Fibre.ATG.Local FC.Positive
variable {A E : Type} [CommRing A] [Field E] [IsDomain A]
    {q : ℕ} {v : Val E} {p : Period A q v} {r : Chart p} {x : ℚ}
    {c d δ : ℝ} {M : Pattern} {t : Template q}
    (h : Zone r x c) (ht : r.Represents t) (hm : M∈patterns)

include h ht hm in
theorem low_two (hn : M.1=2) (hd : Ge v r.D d) :
    min (x:ℝ) d ≤ t.shift M 0 0 x + t.shift M 0 1 x := by
  have hl := h.low ht hm (by omega)
  have hj : 1<arity M 0 := show 1<M.1 from by omega
  obtain ⟨a,b,_,he⟩ := ht.attain hm (k:=0) (by decide) hj h.left
  simp only [Chart.layer,one_ne_zero,ite_false] at he
  obtain ⟨C,hC,hH⟩ := he
  have ha : p.shift x ∣ p.ξ*C := by
    rw [← hC,Chart.row,p.fr_zero,p.fr_zero]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left h.shift_div _)
  obtain ⟨z,rfl⟩ := p.saturated (p.xi_ne h.prime h.val) (p.order x h.left).ne ha
  have hv : Ge v (p.θ (p.shift x*z)) (x:ℝ) := by
    rw [map_mul]
    simpa only [add_zero] using (p.order x h.left).ge.mul (p.integral z)
  have hd' : Ge v (r.D*p.θ (p.fr 0 b)) d := by
    simpa only [add_zero] using hd.mul (p.integral (p.fr 0 b))
  have hh := WithTop.coe_le_coe.mp
    (((hv.down (min_le_left _ _)).add (hd'.down (min_le_right _ _))).trans_eq hH)
  simp only [full,pow_zero,one_mul] at hl hh
  linarith only [hl,hh]

include h ht hm in
theorem first_two (hn : M.1=2) (hu : 0<M.2.1) (hd : Fixed (v r.D) c δ) :
    upper q c δ x ≤ t.shift M 1 0 x := by
  obtain ⟨a,b,d,hc,hl⟩ := ht.common h.prime h.val hm hn (k:=1) le_rfl (by decide)
    hu h.left (h.contact.down h.xle)
  rw [hc.upper (p.brShift _ h.left),pow_one,pow_one] at hl
  have hb := hc.transport h.prime h.val (k:=1) le_rfl (p.order x h.left).ne
  rw [pow_one] at hb
  have he : ShiftedFirst v q r.Y r.D x (t.shift M 1 0 x) :=
    ⟨_,_,_,_,p.order _ h.left,p.contact h.prime h.val (k:=1) le_rfl,hb,hl⟩
  exact he.bound h.prime.one_lt.le h.contact (h.x0.trans h.xle) h.xle hd

include h ht hm in
theorem bound_210 (hn : M.1=2) (hu : 0<M.2.1) (hd : Ge v r.D d) :
    pairJ q c d x ≤ t.shift M 0 0 x + t.shift M 0 1 x + t.shift M 1 0 x/q := by
  obtain ⟨δ,he,hδ⟩ := fixed_exists hd c
  exact (pair_shift (by exact_mod_cast h.prime.two_le) hδ c x).trans
    (add_le_add (h.low_two ht hm hn he.le)
      (div_le_div_of_nonneg_right (h.first_two ht hm hn hu he) (by positivity)))

include h ht hm in
theorem second_two (hn : M.1=2) (hu : M.2.1=2) (hd : Fixed (v r.D) c δ) :
    min ((q:ℝ)*x) (δ+e₂ q (δ-x)) ≤ full t M 1 1 x := by
  have hj : 1<arity M 1 := show 1<M.2.1 from by omega
  obtain ⟨a,b,hp,he⟩ := ht.attain hm (k:=1) (by decide) hj h.left
  have hz : arity M 0=2 := hn
  have hh := hp 0 (by decide) (by omega)
  rw [hz] at hh
  obtain ⟨z,hz⟩ := Chart.common (p.xi_ne h.prime h.val) (p.brShift _ h.left)
    (p.order x h.left).ne ((show v (p.θ (p.shift x))=↑(x:ℝ) from p.order x h.left).le.trans
    (h.contact.down h.xle)) (dvd_mul_right _ _) hh
  have hB := hz.transport h.prime h.val (k:=1) le_rfl (p.order _ h.left).ne
  rw [pow_one] at hB
  have hb := (hB.bounds (hd.quot (p.order _ h.left) h.xle)).2
  simp only [Chart.layer,one_ne_zero,ite_false] at he
  obtain ⟨C,hC,hH⟩ := he
  have hs := (show Ge v r.D δ from hd.le).mul hb
  exact WithTop.coe_le_coe.mp
    ((((h.coeff_floor hC).down (min_le_left _ _)).add (hs.down (min_le_right _ _))).trans_eq hH)

include h ht hm in
theorem top (hu : M.2.1=2) (hw : 0<M.2.2) (hd : Fixed (v r.D) c δ) :
    upper q c δ ((q:ℝ)*x) ≤ t.shift M 2 0 x := by
  obtain ⟨a,b,hp,he⟩ := ht.attain hm (k:=2) le_rfl hw h.left
  have hz : arity M 1=2 := hu
  have hh := hp 1 (by decide) (by omega)
  rw [hz] at hh
  change r.vanishes 0 2 (p.fr 1 (p.shift x*a)) (p.fr 1 b) at hh
  have hr : p.br (p.fr 1 (p.shift x)) := by
    rw [p.fr_br (p.brShift _ h.left)]
    exact p.br_pow (p.brShift _ h.left) _
  obtain ⟨z,hz⟩ := Chart.common (p.xi_ne h.prime h.val) hr h.upper_shift.ne
    ((show v (p.θ (p.fr 1 (p.shift x)))=↑((q:ℝ)*x) from h.upper_shift).le.trans
      (h.contact.down h.middle)) (by rw [map_mul]; exact dvd_mul_right _ _) hh
  have hB := hz.transport h.prime h.val (k:=1) le_rfl h.upper_shift.ne
  rw [pow_one] at hB
  change Eqv v (p.θ (r.row 1 (p.fr 1 (p.shift x*a)) (p.fr 1 b)))
    (t.shift M 2 0 x+(q:ℝ)^2*x/2) at he
  rw [hz.upper hr, pow_one, sq, mul_assoc (q:ℝ)] at he
  have hl : ShiftedFirst v q r.Y r.D ((q:ℝ)*x) (t.shift M 2 0 x) :=
    ⟨_,_,_,_,h.upper_shift,p.contact h.prime h.val (k:=1) le_rfl,hB,he⟩
  exact hl.bound h.prime.one_lt.le h.contact (h.x0.trans h.xle) h.middle hd

end FC.Thirteen.Zone
#print axioms FC.Thirteen.Zone.bound_210
#print axioms FC.Thirteen.Zone.second_two
#print axioms FC.Thirteen.Zone.top
