import Gauss
namespace SFC3
open Normal

set_option maxHeartbeats 1200000 in
theorem Cubic.change_comp_int (G : Cubic ℤ) (M N : BasisMap ℤ) :
    (G.change M).change N = G.change (M.comp N) := by
  simp only [Cubic.change, Cubic.eval, BasisMap.comp,BasisMap.fst,BasisMap.snd]
  congr 1 <;> ring

def Window (G : Cubic ℤ) :=
  (G.A = 0 ∧ 0 < G.B ∧ 0 ≤ G.C ∧ G.C ≤ G.B) ∨ (0 < G.A ∧ 0 ≤ 2*G.B ∧ 2*G.B ≤ G.A)

def tri (e k f : ℤ) : BasisMap ℤ := ⟨e,k,0,f⟩

theorem tri_unimod {e f : ℤ} (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) (k : ℤ) :
    Unimod (tri e k f) := by
  rcases he with h|h <;> rcases hf with g|g <;> simp [Unimod,BasisMap.det,tri,h,g]

theorem tri_form (G : Cubic ℤ) {e : ℤ} (he : e = 1 ∨ e = -1) (k f : ℤ) :
    (G.change (tri e k f)).A = e*G.A ∧ (G.change (tri e k f)).B = k*G.A+f*G.B ∧
    (G.change (tri e k f)).U = f^2*G.U := by
  rcases he with h|h <;>
    simp [Cubic.U,Cubic.change,Cubic.eval,tri,h] <;> (repeat' apply And.intro) <;> ring

theorem orient (x : ℤ) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e*x = |x| := by
  rcases le_total 0 x with h|h
  · exact ⟨1,Or.inl rfl,by rw [abs_of_nonneg h];ring⟩
  · exact ⟨-1,Or.inr rfl,by rw [abs_of_nonpos h];ring⟩

theorem trim (G : Cubic ℤ) (hG : G.delta ≠ 0) :
    ∃ e k f, (e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧ Window (G.change (tri e k f)) := by
  by_cases hz : G.A = 0
  · have hb : G.B ≠ 0 := by
      intro h
      exact hG (by simp [Cubic.delta,Cubic.U,Cubic.V,hz,h])
    obtain ⟨f,hf,hb'⟩ := orient G.B
    obtain ⟨k,hk⟩ := near (2*G.B) G.C (by exact_mod_cast mul_ne_zero (by decide : (2:ℤ) ≠ 0) hb)
    have hc : |2*(G.C-k*(2*G.B))| ≤ |2*G.B| := by exact_mod_cast hk
    rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)] at hc
    obtain ⟨e,he,he'⟩ := orient (G.C-k*(2*G.B))
    have hc' : (G.change (tri e (-k*f) f)).C = e*(G.C-k*(2*G.B)) := by
      rcases hf with g|g <;> simp [Cubic.change,tri,hz,g] <;> ring
    refine ⟨e,-k*f,f,he,hf,Or.inl ?_⟩
    rw [(tri_form G he _ _).1,(tri_form G he _ _).2.1,hc',hb',he',hz,mul_zero,mul_zero,zero_add]
    exact ⟨rfl,abs_pos.mpr hb,abs_nonneg _,by linarith only [hc]⟩
  obtain ⟨e,he,ha⟩ := orient G.A
  obtain ⟨k,hk⟩ := near G.A G.B (by exact_mod_cast hz)
  have hc : |2*(G.B-k*G.A)| ≤ |G.A| := by exact_mod_cast hk
  have hd := abs_le.mp hc
  have hp := abs_pos.mpr hz
  by_cases h : 0 ≤ G.B-k*G.A
  · refine ⟨e,-k,1,he,Or.inl rfl,Or.inr ?_⟩
    rw [(tri_form G he _ _).1,(tri_form G he _ _).2.1,ha]
    exact ⟨hp, by linarith, by linarith⟩
  · refine ⟨e,k,-1,he,Or.inr rfl,Or.inr ?_⟩
    rw [(tri_form G he _ _).1,(tri_form G he _ _).2.1,ha]
    exact ⟨hp, by linarith, by linarith⟩

theorem Normal.Shortest.triangular {P : BasisMap ℝ} {M : BasisMap ℤ} (h : Shortest P M)
    {e : ℤ} (he : e = 1 ∨ e = -1) (k f : ℤ) : Shortest P (M.comp (tri e k f)) := by
  intro N hN
  apply le_trans _ (h N hN)
  apply le_of_eq
  rcases he with g|g <;>
    simp [tri,BasisMap.comp,BasisMap.fst,BasisMap.snd,normSq,g]
  ring

theorem trim_preserves (G : Cubic ℤ) {e f : ℤ}
    (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) (k : ℤ) :
    (G.change (tri e k f)).A^4 = G.A^4 ∧ (G.change (tri e k f)).U = G.U := by
  rw [(tri_form G he _ _).1,(tri_form G he _ _).2.2]
  rcases he with a|a <;> rcases hf with b|b <;> rw [a,b] <;> norm_num <;> ring

end SFC3
