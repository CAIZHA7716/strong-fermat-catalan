import XJetTests

/-! Compare the sum over all twelve marks with the arithmetic ledger.
All reindexing is local and precedes the averaging over places. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.X
open Jet Gain Cubic Local24

variable {K : Type} [Field K] [CharZero K] {v : Val K}
  {n A B C q : ℕ} {t : K} {d g : ℝ}

namespace Marked
variable (r : Marked K A B C)

theorem idle (h : Input n A B C) (hv : Normal v q) (hq : q.Prime)
    (ha : ν q A=0) (hd : r.content v=↑d) (hs : r.Sample v q g) :
    lowerX n q (A.factorization q) (B.factorization q) ≤ g+saved C q d := by
  obtain ⟨E,inst,j,hz,_⟩ := hs
  have hz' := r.zero hq (hz (.inl ha)) (r.p.idle h hv hq j r.hz r.hu ha)
    (by unfold baseLoss e₃;split_ifs <;> norm_num)
  have he := r.save h hv hd
  have ha' : A.factorization q=0 := by unfold ν Octic.m at ha;exact_mod_cast ha
  rw [ha']
  by_cases h2 : q=2
  · subst q
    have hh := Zero.f_two (h:=baseLoss n 2+e₃ 2/2)
      (by unfold baseLoss e₃;split_ifs <;> norm_num) hz'
    by_cases hn : n=4 <;>
      norm_num [lowerX,twoX,loss2,baseLoss,e₃,hn] at hh ⊢ <;> linarith only [hh,he]
  by_cases h3 : q=3
  · subst q
    have hh := Zero.f_three (h:=baseLoss n 3+e₃ 3/2) (by norm_num [baseLoss,e₃]) hz'
    norm_num [lowerX,loss3,baseLoss,e₃] at hh ⊢
    linarith only [hh,he]
  simp only [lowerX,h2,h3,ite_false,ite_true]
  exact add_nonneg (Zero.no_loss (P:=f) (p:=q) (by exact_mod_cast hq.two_le)
    (by simpa [baseLoss,e₃,h2,h3] using hz')) he

theorem low (h : Input n A B C) (hv : Normal v q) (hq : q.Prime)
    (ha : ν q A=1) (hd : r.content v=↑d) (hs : r.Sample v q g) :
    lowerX n q (A.factorization q) (B.factorization q) ≤ g+saved C q d := by
  have ha' : A.factorization q=1 := by unfold ν Octic.m at ha;exact_mod_cast ha
  have h2 : q=2 := by have hh := h.aa q;omega
  subst q
  obtain ⟨E,inst,j,hz,_⟩ := hs
  have hz' := r.zero hq (hz (.inr ha)) (r.p.low h hv j r.hz r.hu ha) (by norm_num)
  have hh := Zero.f_two (h:=3/2) (by norm_num) hz'
  simp only [lowerX,twoX,ha',ite_true]
  linarith only [hh,r.save_low h hv ha hd]

theorem off (h : Input n A B C) (hv : Normal v q) (hq : q.Prime)
    (ha : 3+e₂ q≤ν q A) (ht : Deep v q (ν q A) t)
    (he : r.p.t=t ∨ r.p.t= -t) (hd : r.content v=↑d) (hs : r.Sample v q g) :
    offRate q ≤ g+saved C q d := by
  obtain ⟨E,inst,j,_,hz⟩ := hs
  have hz' := r.zero hq ((hz ha t ht).1 he) (r.p.off h hv hq j ha ht he r.hu r.hz) (off_pos q)
  have hc := r.save_off h ha ht he hd
  by_cases h2 : q=2
  · subst q
    have hh := Zero.f_two (off_pos 2) hz'
    norm_num [offRate,loss2,offLoss,e₂,Octic.e,e₃] at hh hc ⊢
    linarith only [hh,hc]
  by_cases h3 : q=3
  · subst q
    have hh := Zero.f_three (off_pos 3) hz'
    norm_num [offRate,loss3,offLoss,e₂,Octic.e,e₃] at hh hc ⊢
    linarith only [hh,hc]
  simp only [offRate,h2,h3,ite_false]
  exact add_nonneg (Zero.no_loss (P:=f) (p:=q) (by exact_mod_cast hq.two_le)
    (by simpa [offLoss,e₂,Octic.e,e₃,h2,h3] using hz')) (r.save h hv hd)

theorem quote (h : Input n A B C) (hv : Normal v q) (hq : q.Prime)
    (ha : 3+e₂ q≤ν q A) (ht : Deep v q (ν q A) t) (k : Index)
    (he : r.p.t=phase k.1 k.2.1 r.p.i*t) (hd : r.content v=↑d) (hs : r.Sample v q g) :
    ask q (ν q A) k ≤ g+saved C q d := by
  rcases k with ⟨a,l,i⟩
  cases a
  · apply r.off h hv hq ha ht _ hd hs
    cases l <;> simp [phase,eps] at he
    · exact .inl he
    · exact .inr he
  · obtain ⟨E,inst,j,_,hz⟩ := hs
    have he' : r.p.t=turn l r.p.i*t := he
    obtain ⟨s,hf,hc,hj⟩ := r.p.active h hv hq j ha ht he' r.hu r.hz
    exact paid hq ha ((hz ha t ht).2 l he' s hf hc.ge) hc hj
      (r.save_active h hv hq j ha ht he' hd)

end Marked

theorem Orbit.localBound (r : Orbit K A B C)
    (h : Input n A B C) (hv : Normal v q) (hq : q.Prime) (d g : Index → ℝ)
    (hd : ∀ k,(r.point k).content v=↑(d k)) (hs : ∀ k,(r.point k).Sample v q (g k)) :
    12*lowerX n q (A.factorization q) (B.factorization q) ≤ ∑ k,(g k+saved C q (d k)) := by
  by_cases he : ν q A=0 ∨ ν q A=1
  · have hh (k : Index) : lowerX n q (A.factorization q) (B.factorization q) ≤
        g k+saved C q (d k) := by
      rcases he with ha|ha
      · exact (r.point k).idle h hv hq ha (hd k) (hs k)
      · exact (r.point k).low h hv hq ha (hd k) (hs k)
    simpa [Index,PairIdx] using (Finset.sum_le_sum (s:=Finset.univ) fun k _ => hh k)
  have ha := heavy h (not_or.mp he).1 (not_or.mp he).2
  obtain ⟨σ,t,ht,he'⟩ := r.select h hv hq ha
  rw [← Equiv.sum_comp σ (fun k => g k+saved C q (d k))]
  apply (offer n _ ha).trans
  exact Finset.sum_le_sum fun k _ =>
    (r.point (σ k)).quote h hv hq ha ht k (he' k) (hd (σ k)) (hs (σ k))

end FC.Fibre.X
#print axioms FC.Fibre.X.Orbit.localBound
