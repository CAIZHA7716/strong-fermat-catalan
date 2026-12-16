import OcticJetNear

/-! Four inverse/sign choices and their quarter turns. At each
positive place the permutation only exchanges members of the same
pair. The same labels will be used for height and gain. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Octic
open Jet Gain

def swap (s : Fin 4 → Bool) (i : PairIdx 4) : PairIdx 4 :=
  (if s i.2 then !i.1 else i.1,i.2)

theorem swap_swap (s : Fin 4 → Bool) (i : PairIdx 4) : swap s (swap s i)=i := by
  obtain ⟨b,j⟩ := i
  cases h : s j <;> simp [swap,h]

def perm (s : Fin 4 → Bool) : Equiv.Perm (PairIdx 4) :=
  ⟨swap s,swap s,swap_swap s,swap_swap s⟩

variable {K : Type} [Field K] [CharZero K] {v : Val K} {x z B q : ℕ}

namespace Root
variable (r : Root K B z)

def base (hz : 0<z) (i : Fin 4) : Root K B z :=
  if i=0 then r else if i=1 then r.neg else if i=2 then r.inv hz else (r.inv hz).neg

def mark (hz : 0<z) (i : PairIdx 4) : Root K B z :=
  if i.1 then (r.base hz i.2).rot else r.base hz i.2

def style (v : Val K) (q : ℕ) (b : Bool) :=
  let c := m q B/2
  if b then r.Slope v c (c-1) else r.Axis v c (c-1)

theorem assign (h : Input x z B) (hv : Place v q) (hq : q.Prime) (hb : 7≤m q B) :
    ∃ σ : Equiv.Perm (PairIdx 4), ∀ i, (r.mark h.hz (σ i)).style v q i.1 := by
  have h0 : ∀ j : Fin 4, ∃ s : Bool, ∀ b : Bool,
      (r.mark h.hz (if s then !b else b,j)).style v q b := by
    intro j
    rcases (r.base h.hz j).pair h hv hq hb with h₁|h₁
    · refine ⟨false,?_⟩
      intro b
      cases b
      · exact h₁.1
      · exact h₁.2
    · refine ⟨true,?_⟩
      intro b
      cases b
      · exact h₁.2
      · exact h₁.1
  choose s hs using h0
  exact ⟨perm s,fun i => hs i.2 i.1⟩

theorem orbit_sum (hz : 0<z) (F : Root K B z → ℝ) (a : ℝ)
    (hn : ∀ p : Root K B z, F p.neg=F p) (ht : ∀ p : Root K B z, F p.rot=F p)
    (hi : F r+F (r.inv hz)=2*a) :
    (∑ i, F (r.mark hz i))=(Fintype.card (PairIdx 4):ℝ)*a := by
  simp [PairIdx,Fintype.sum_prod_type,Fin.sum_univ_succ,mark,base,hn,ht]
  linarith only [hi]

def order (v : Val K) := (v r.U).untop₀

theorem value (hz : 0<z) (v : Val K) : Eqv v r.U (r.order v) := by
  obtain ⟨d,hd⟩ := Jet.finite v (r.nz hz)
  unfold order Eqv
  rw [show v r.U=↑d from hd,WithTop.untop₀_coe]

theorem order_sum (hz : 0<z) (v : Val K) : (∑ i, (r.mark hz i).order v)=0 := by
  have h := r.orbit_sum hz (fun p => p.order v) 0
  simp only [mul_zero] at h
  apply h
  · intro p
    exact (p.neg.value hz v).unique (p.value hz v).neg
  · intro p
    have hh : Eqv v p.rot.U (p.order v) := by
      change Eqv v (p.i*p.U) _
      simpa using (val_i v p.hi).mul (p.value hz v)
    exact (p.rot.value hz v).unique hh
  · have hh := ((r.inv hz).value hz v).unique (r.value hz v).inv
    linarith only [hh]

def minRow (v : Val K) := min (v r.X) (v r.Y)

theorem finite_bound (h : Input x z B) (hv : Place v q) (hq : q.Prime)
    (a : PairIdx 4 → ℝ) (ha : ∀ i, (r.mark h.hz i).minRow v=↑(a i)) :
    (Fintype.card (PairIdx 4):ℝ)*(e q/4-m q (z^4)/8) ≤ ∑ i, a i := by
  have hi : ∀ i, (r.mark h.hz i).order v/2-m q (z^4)/8+e q/4 ≤ a i := by
    intro i
    have ht := (r.mark h.hz i).height h hv hq ((r.mark h.hz i).value h.hz v)
    exact WithTop.coe_le_coe.mp ((le_min ht.1 ht.2).trans (ha i).le)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,r.order_sum h.hz v,
    Finset.sum_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul] at hh
  linarith only [hh]

end Root
end FC.Fibre.Octic
#print axioms FC.Fibre.Octic.Root.assign
#print axioms FC.Fibre.Octic.Root.finite_bound
