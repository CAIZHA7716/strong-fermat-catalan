import ATGMarkVolume

/-! Fully specified order list and volume formula. The only algebraic data are evaluation rings, a compatible contact table and matrices with determinant of valuation zero. Every layer and kernel update is computed from them. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet

variable {A L E I : Type} [CommRing A] [CommRing L] [Field E] {v : Val E}
variable [Fintype I] [DecidableEq I]

def extra (n : ℕ) (a t : I → ℕ) (i : I) := n*t i - (n/2)*a i

omit [Fintype I] [DecidableEq I] in
theorem extra_mean {n : ℕ} {a t : I → ℕ} (hn : Even n) (ht : ∀ i,a i≤2*t i) :
    mean n a (extra n a t)=fun i => (n:ℝ)*castOrd t i := by
  funext i
  have h := Sym.integral_order (a:=a i) (t:=t i) hn (ht i) 0
  rw [Sym.order,Sym.center,Nat.cast_zero,zero_sub,mul_zero,add_zero] at h
  unfold mean extra castOrd
  linarith

omit [Fintype I] [DecidableEq I] in
theorem final_order {n : ℕ} {a t : I → ℕ} (hn : Even n) (ht : ∀ i,a i≤2*t i)
    (i : I) (j : Ix n) :
    ((extra n a t i + a i*j.val:ℕ):ℝ)=Sym.order n (a i) (t i) j.val :=
  (Sym.integral_order hn (ht i) j.val).symm

def commonLayers (n : ℕ) (l : List I) (t : I → ℕ) :=
  Classical.choose (orders_exists (extra n (orders l) t))

theorem common_eq (n : ℕ) (l : List I) (t : I → ℕ) :
    orders (commonLayers n l t) = extra n (orders l) t :=
  Classical.choose_spec (orders_exists (extra n (orders l) t))

namespace System
variable (s : System A L v I)

def baseVolume (l : List I) := volume (s.initialProgram 1 l)
def powerVolume (n : ℕ) (l : List I) (t : I → ℕ) :=
  volume (s.allProgram n l (commonLayers n l t))

theorem transfer [IsDomain L] {n : ℕ} (l : List I) (t : I → ℕ) (hn : Even n)
    (ht : ∀ i,orders l i≤2*t i) :
    s.powerVolume n l t =
      Sym.J n*(s.baseVolume l-s.q.scalar (castOrd (orders l))/2)+
        Sym.rank n*n^2*s.q.scalar (castOrd t) := by
  rw [powerVolume,baseVolume,s.sym,common_eq,extra_mean hn ht,s.q.scalar_scale,mul_assoc]

end System

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.System.transfer
#print axioms FC.Fibre.ATG.H.Power.final_order
