import Trim
import Branches

/-! Integer representatives with a shortest first column. -/
namespace SFC3
open Normal
variable {a b d m r : ℤ}

theorem int_bounds {G : Cubic ℤ} {Q : BasisMap ℝ} (hr : GaussReduced Q)
    (hdet : |Q.det| = t d) (hG : G.real = (standard d).change Q) :
    27*G.A^4 ≤ 256*|d| ∧ 3*G.U^2 ≤ 4*|d| := by
  have h := coefficient_bounds hr hdet
  dsimp only at h
  rw [← hG] at h
  simp only [Cubic.U,Cubic.real] at h
  unfold Cubic.U
  exact_mod_cast h

/-- Same first column up to sign. The final two columns need not be Gauss reduced. -/
theorem normalize_rep (F : Cubic ℤ) (P : BasisMap ℝ) (M : BasisMap ℤ)
    (hM : Unimod M) (hs : Shortest P M) (hne : (F.change M).delta ≠ 0) :
    ∃ N : BasisMap ℤ, Unimod N ∧ Shortest P N ∧
      ((N.p,N.u) = (M.p,M.u) ∨ (N.p,N.u) = (-M.p,-M.u)) ∧
      Window (F.change N) ∧ (F.change N).A^4 = (F.change M).A^4 ∧
      (F.change N).U = (F.change M).U := by
  obtain ⟨e,k,f,he,hf,hw⟩ := trim (F.change M) hne
  refine ⟨_,hM.comp (tri_unimod he hf k),hs.triangular he k f,?_,?_⟩
  · rcases he with g|g <;>
      simp [BasisMap.comp,tri,BasisMap.fst,BasisMap.snd,g]
  · rw [← Cubic.change_comp_int]
    exact ⟨hw,trim_preserves _ he hf k⟩

structure Representative (a b d m : ℤ) (G : Cubic ℤ) : Prop where
  delta : G.delta = 4*d
  target : ∃ x y, Int.gcd x y = 1 ∧ G.eval x y = m ∧ G.H x y = -b
  boundA : 27*G.A^4 ≤ 256*|d|
  boundU : 3*G.U^2 ≤ 4*|d|
  window : Window G
  evenV : 2 ∣ G.V
  evenBC : 2 ∣ G.A → 2 ∣ G.B*G.C
  k_eq : ∃ K : ℤ, 2*K = G.J ∧ K^2 = G.U^3+d*G.A^2
  zero : G.A = 0 → ∃ t : ℤ, t^3+3*b*t = 2*a

/-- Full witnesses, including the original lift and the final unimodular basis. -/
theorem representative (hm : 0 < m) (hd : d ≠ 0) (eq : a^2+b^3 = d*m^2)
    (cop : Int.gcd b m = 1) :
    ∃ (r : ℤ) (ρ : ℝ) (N : BasisMap ℤ), Descent a b d m r ∧
      ρ^3+3*b*ρ = 2*a ∧ star ρ b ≠ 0 ∧ Unimod N ∧ Shortest (P d m r ρ b) N ∧
      ((reduced a b m r).change N).real =
        (standard d).change ((P d m r ρ b).comp N.real) ∧
      Representative a b d m ((reduced a b m r).change N) := by
  obtain ⟨r,ρ,z,hρ,hD,hp,hall⟩ := model hm hd eq cop
  have hn : (P d m r ρ b).det ≠ 0 := by
    rw [hp]
    apply mul_ne_zero _ (t_pos (by exact_mod_cast hd)).ne'
    unfold s
    split <;> norm_num
  obtain ⟨M,hM,hs,hr⟩ := gauss_exists _ hn
  obtain ⟨hδ,_,he,ha,_⟩ := hall M hM
  obtain ⟨hA,hU⟩ := int_bounds (d := d) hr ha he
  obtain ⟨N,hN,hmin,_,hw,h4,hu⟩ := normalize_rep (reduced a b m r) _ M hM hs
    (by rw [hδ]; exact mul_ne_zero (by decide) hd)
  obtain ⟨hg,hz,he',_,_⟩ := hall N hN
  refine ⟨r,ρ,N,z,hρ,hD,hN,hmin,he',hg,hz,?_,?_,hw,Cubic.even_V hg,
    Cubic.even_BC hg,Cubic.integral_K hg,?_⟩
  · rw [h4]; exact hA
  · rw [hu]; exact hU
  · intro h0
    have hne : N.det ≠ 0 := by rcases hN with e|e <;> rw [e] <;> norm_num
    obtain ⟨_,t,_,ht⟩ := z.zero_root hm N hne h0
    exact ⟨t,ht⟩

theorem integer_representative (hm : 0 < m) (hd : d ≠ 0) (eq : a^2+b^3 = d*m^2)
    (cop : Int.gcd b m = 1) : ∃ G : Cubic ℤ, Representative a b d m G := by
  obtain ⟨r,ρ,N,_,_,_,_,_,_,h⟩ := representative hm hd eq cop
  exact ⟨_,h⟩

end SFC3
