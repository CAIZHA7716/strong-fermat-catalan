import RowBasis
import Directions
import Trim

namespace SFC3.Lattice
open SFC3.Lift

/-- Divisibility of the four ordinary coefficients, including the factors 3. -/
structure Divides (m : ℤ) (F : Cubic ℤ) : Prop where
  a : m ∣ F.A
  b : m ∣ 3*F.B
  c : m ∣ 3*F.C
  d : m ∣ F.D

variable {m M t : ℤ} {p : ℕ} {G : Cubic ℤ} {P : BasisMap ℤ}

theorem Divides.eval (h : Divides m G) (x y : ℤ) : m ∣ G.eval x y := by
  unfold Cubic.eval
  exact dvd_add (dvd_add (dvd_add (h.a.mul_right _) ((h.b.mul_right _).mul_right _))
    ((h.c.mul_right _).mul_right _)) (h.d.mul_right _)

theorem Divides.change (h : Divides m G) (N : BasisMap ℤ) :
    Divides m (G.change N) := by
  refine ⟨h.eval _ _,?_,?_,h.eval _ _⟩
  · simp only [Cubic.change,mul_add (3:ℤ),← mul_assoc (3:ℤ)]
    exact dvd_add (dvd_add (dvd_add (((h.a.mul_left _).mul_right _).mul_right _)
        (h.b.mul_right _)) (h.c.mul_right _)) (((h.d.mul_left _).mul_right _).mul_right _)
  · simp only [Cubic.change,mul_add (3:ℤ),← mul_assoc (3:ℤ)]
    exact dvd_add (dvd_add (dvd_add (((h.a.mul_left _).mul_right _).mul_right _)
        (h.b.mul_right _)) (h.c.mul_right _)) (((h.d.mul_left _).mul_right _).mul_right _)

def chart (t M : ℤ) : BasisMap ℤ := ⟨1,0,t,M⟩

theorem chart_change (G : Cubic ℤ) (t M : ℤ) :
    G.change (chart t M) = ⟨F G t,M*L G t,M^2*(G.C+G.D*t),G.D*M^3⟩ := by
  simp only [Cubic.change,chart,F,L,Cubic.eval]
  congr 1 <;> ring

theorem chart_divides (hm : (p:ℤ) ∣ M) (hf : g p*M ∣ F G t) :
    Divides (g p*M) (G.change (chart t M)) := by
  rw [chart_change]
  obtain ⟨v,hv⟩ := (g_dvd p).trans hm
  have eq := g_mul p
  refine ⟨hf,⟨(3/g p)*L G t,?_⟩,⟨(3/g p)*M*(G.C+G.D*t),?_⟩,⟨G.D*v*M,?_⟩⟩
  · dsimp
    linear_combination -M*L G t*eq
  · dsimp
    linear_combination -M^2*(G.C+G.D*t)*eq
  · dsimp
    linear_combination G.D*M^2*hv

theorem affine_divides (hm : (p:ℤ) ∣ M) (hf : g p*M ∣ G.eval 1 t)
    (hu : M ∣ P.u-t*P.p) (hv : M ∣ P.v-t*P.q) :
    Divides (g p*M) (G.change P) := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  let N : BasisMap ℤ := ⟨P.p,P.q,i,j⟩
  have hc : (chart t M).comp N = P := by
    simp only [chart,N,BasisMap.comp,BasisMap.fst,BasisMap.snd,one_mul,zero_mul,add_zero]
    rw [← hi,← hj,add_sub_cancel,add_sub_cancel]
  have hd := (chart_divides (G := G) (t := t) hm hf).change N
  rwa [Cubic.change_comp_int,hc] at hd

theorem swapped_divides (hm : (p:ℤ) ∣ M) (hf : g p*M ∣ G.eval t 1)
    (hu : M ∣ P.p-t*P.u) (hv : M ∣ P.q-t*P.v) :
    Divides (g p*M) (G.change P) := by
  let S : BasisMap ℤ := ⟨0,1,1,0⟩
  let N : BasisMap ℤ := ⟨P.u,P.v,P.p,P.q⟩
  have hs : G.change S = swap G := by
    simp [Cubic.change,Cubic.eval,S,swap]
  have hc : S.comp N = P := by
    simp [S,N,BasisMap.comp,BasisMap.fst,BasisMap.snd]
  have hf' : g p*M ∣ (swap G).eval 1 t := by rwa [swap_eval]
  have hd := affine_divides (P := N) hm hf' hu hv
  rwa [← hs,Cubic.change_comp_int,hc] at hd

end SFC3.Lattice
