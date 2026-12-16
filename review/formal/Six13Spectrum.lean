import Six13Arch
import Six13Tests
import ATGEisen
import FeeBridgeTests

/-! Apply one global law to one homogeneous mark. All finite places
are retained until both the row content and the tail have been controlled.
The same local test handles the places inside and outside the support. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Fibre.Six13
open Jet Refined
open Six (m m_eq m_ge)
variable {K : Type} [Field K] {a B C b c q : ℕ}

def menu (C q : ℕ) : Choice.Menu :=
  fun l u => l=false ∧ m q C≠0 ∧ u=weight q C

theorem finite_menu (C q : ℕ) : Choice.FiniteMenu (menu C q) := by
  intro l
  exact (Set.finite_singleton (weight q C)).subset (fun _ h => h.2.2)

def Root.sidesAt (r : Root K a B C) : Spectral.EisenRows K Unit :=
  ⟨r.z,fun _ => r.L,fun _ => r.R,r.hz⟩

namespace Root
variable (r : Root K a B C) (s : Spectral.PlacesData K C B)

theorem outside_row (hp : Input a B C) (hq : q.Prime)
    (h : q∉s.p.S) (t : ℕ) (ht : t∈s.p.above q) : r.sidesAt.row s () q t=0 := by
  obtain ⟨_,h3,_,hb⟩ := Tail.away s.p hp.hp.2.2.1 hp.hp.2.1 hq h
  have hv := s.normalized q hq t ht
  have sc := normal_at hv
  unfold At at sc
  rw [ite_eq_right h3] at sc
  obtain ⟨hx,hy⟩ := r.units hp hv (by simp [m,hb])
  have hu : Eqv (s.v q t) r.U 0 := by simpa using r.Uval hx hy
  change r.row (s.v q t)=0
  rw [r.row_eq hv hx hy,extra,Tail.vanish sc (eisen r.hz) hu.ge,hu.ord]
  simp

theorem whole (hp : Input a B C) {z : ℝ} (hz : ∀ φ, r.infinity φ=arch6 (a^2) B C z) :
    r.sidesAt.whole s () = arch6 (a^2) B C z - total s.p (r.sidesAt.row s ()) := by
  unfold Spectral.EisenRows.whole
  rw [Spectral.sum_of_support (p:=s.p) (fun _ hq => r.outside_row s hp hq)]
  change (∑ k∈s.embeddings, s.weight k * r.infinity (s.emb k)) - _ = _
  simp_rw [hz]
  rw [← Finset.sum_mul,s.mass,one_mul]

variable [CharZero K]

theorem right_ne (hp : Input a B C) : r.R≠0 := by
  have hB : (B:K)≠0 := by exact_mod_cast hp.hp.2.1.ne'
  have hY : r.Y≠0 := by
    intro h
    rcases r.product hp with hh|hh
    · rw [h,mul_zero] at hh;exact hB hh.symm
    · rw [h,mul_zero] at hh;exact neg_ne_zero.mpr hB hh.symm
  intro h
  exact hY (show (a:K)-r.y=0 by rw [← r.hr,h,zero_pow (by decide : 3≠0)])

variable (u : Root K a (b^3) (c^13)) (p : Spectral.PlacesData K (c^13) (b^3))

theorem read (hp : Input a (b^3) (c^13))
    (hn : a^2+c^13=b^3 → Thirteen.Negative a c)
    (src : u.sidesAt.source p Local6.f2 (menu (c^13)) (fun _ => False)) :
    D6 13 (a^2) (b^3) (c^13) := by
  obtain ⟨x,z,hs,hz⟩ := u.surface hp
  obtain ⟨raw,loc,comp⟩ := u.sidesAt.picks p Local6.f2 (menu (c^13)) (fun _ => False)
    (fun _ => u.right_ne hp) Positive.supported_f2 (finite_menu _) src
  let gain := FeeBridge.perUnit Local6.f2 (raw ())
  let row := u.sidesAt.row p ()
  let score := fun q t => gain q t+row q t
  have hc (q : ℕ) (h : m q (c^13)≠0) : 13≤m q (c^13) := by
    simpa only [Nat.cast_ofNat] using m_ge (k:=13) le_rfl h
  have hb (q : ℕ) (h : m q (b^3)≠0) : 3≤m q (b^3) := by
    simpa only [Nat.cast_ofNat] using m_ge (k:=3) le_rfl h
  have local_bound (q : ℕ) (hq : q.Prime) (t : ℕ) (ht : t∈p.p.above q) :
      Local6.localGain 13 q ((c^13).factorization q) ≤ score q t := by
    have hv := p.normalized q hq t ht
    obtain ⟨E,inst,j,h⟩ := loc q hq t ht
    have cols := (h ()).1
    have hread : u.Reading j q (gain q t) := by
      rw [Reading]
      split
      · exact cols.zero
      next hne =>
        have hm : q∈p.p.S := by
          by_contra ho
          obtain ⟨_,_,he,_⟩ := Tail.away p.p hp.hp.2.2.1 hp.hp.2.1 hq ho
          exact hne (by rw [m,he,Nat.cast_zero])
        obtain ⟨_,_,hc₀,_,hw⟩ := active_data (hc q hne)
        intro y hy hv'
        exact cols.pos false y _ hy (hv'.down hc₀) hw
          (by rw [Spectral.menuAt,ite_eq_left hm];exact ⟨rfl,hne,rfl⟩)
    have hh := u.local_test hp hv hq ⟨E,inst,j,hread⟩ (hb q) (hc q) 0
    exact (ask6_bound (order_ge (k:=13) (n:=13) le_rfl c q) 0).trans (Test.test6 hq hh)
  have hout : FeeBridge.Outside p.p (raw ()) := by
    apply FeeBridge.outside_of_local
    intro q hq ho t ht
    refine ⟨p.positive q hq t ht,?_⟩
    obtain ⟨_,h3,hc',_⟩ := Tail.away p.p hp.hp.2.2.1 hp.hp.2.1 hq ho
    have hn := local_bound q hq t ht
    have hg : 0≤gain q t := by
      simpa only [Local6.localGain,hc',h3,ite_true,ite_false,score,row,
        u.outside_row p hp hq ho t ht,add_zero] using hn
    have hl : 0<lg q := Real.log_pos (by exact_mod_cast hq.one_lt)
    have hm : 0<(Gain.mass Local6.f2:ℝ) := Positive.supported_f2.mass_pos
    simpa only [zero_mul] using (le_div_iff₀ (mul_pos hm hl)).mp hg
  have hu := FeeBridge.compare_all FeeBridge.match_f2 (comp () (u.irrational hp hn)) hout
  rw [u.whole p hp hz] at hu
  refine ⟨x,z,hs,⟨⟨p.p.S,p.p.left,p.p.right,p.p.two,p.p.three,weighted p.p score,?_,?_⟩⟩⟩
  · change total p.p (fun q t => gain q t+row q t) ≤ arch6 (a^2) (b^3) (c^13) z + Fees.fee Fees.F2
    rw [add_total]
    exact (add_le_add_left hu _).trans (le_of_eq (by unfold row;ring))
  · intro q hq
    let L := Local6.localGain 13 q ((c^13).factorization q)
    change L ≤ ∑ t ∈ p.p.above q, p.p.weight q t * score q t
    calc
      _ = (∑ t ∈ p.p.above q, p.p.weight q t)*L := by rw [p.p.unitMass q hq,one_mul]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
          (local_bound q (p.p.prime q hq) t ht) (p.p.nonneg q hq t ht)

end Root
end FC.Fibre.Six13
#print axioms FC.Fibre.Six13.Root.read
