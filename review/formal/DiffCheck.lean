import Factor
import Fifth
import Locate

/-! Common verifier for the normalized factors of |x²−z^(2k)|=y^n.
The three signs refer to (3−g)z^k, v^n and u^n/g², in that order. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace FC.Diff
open Bits Fifth Factors
open FC.Fifth.Order

def target (s : Order) (e d : ℕ) : ℕ :=
  match s with
  | square => e+d
  | fifth => e-d
  | other => d-e

theorem target_eq {s : Order} {a e d : ℕ} (he : eqn s a e d) : target s e d = a := by
  cases s <;> simp only [eqn,target] at he ⊢ <;> omega

def moduli (k : ℕ) : List ℕ :=
  if k=2 then [64,9,5,7,11,13,17,19,23] else
    [9,7,13,19,31,37,43,61,67,73,79,97,103,109,127]

def accept (s : Order) (g n k m r v : ℕ) : Bool :=
  let e := v^n%m
  decide (m.gcd (e.gcd r) = 1) &&
   (List.range m).any fun z => modular s m ((3-g)*z^k%m) e r

def masks (s : Order) (g n k b : ℕ) : List Row :=
  rows (moduli k) fun m r => periodic ((b+n-1)/n) m (accept s g n k m r)

def test (s : Order) (g n k b d v : ℕ) : Bool :=
  let e := v^n
  if e=0 ∨ e=d ∨ e.gcd d≠1 ∨ 2^b≤e then true
  else avoids (fun z => (3-g)*z^k) (target s e d) 1 (width b k) (b+1)

def verifyRow (s : Order) (g n k b : ℕ) (T : List Row) (u : ℕ) : Bool :=
  let w := u^n
  let d := w/g^2
  if w≠g^2*d ∨ d=0 ∨ 2^b≤d then true
  else checkBits (test s g n k b d)
    (intersect d (full ((b+n-1)/n)) T) 4096

def scanFor (s : Order) (g n k b : ℕ) : Bool :=
  let t := masks s g n k b
  (List.range (width (b+2) n)).all (verifyRow s g n k b t)

def scanAll (g n k b : ℕ) := scanFor square g n k b &&
  scanFor fifth g n k b && scanFor other g n k b

theorem accept_of_solution {s : Order} {g n k m d v z : ℕ}
    (hg : (v^n).gcd d=1) (he : eqn s ((3-g)*z^k) (v^n) d) (hm : 0<m) :
    accept s g n k m (d%m) (v%m) = true := by
  simp only [accept,←Nat.pow_mod, Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨gcd_mod hg m, List.any_eq_true.mpr ⟨z%m, List.mem_range.mpr (Nat.mod_lt _ hm),?_⟩⟩
  have h : (3-g)*(z%m)^k%m=(3-g)*z^k%m := by
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
  rw [h]
  exact modular_of_eqn m he

theorem scan_sound {s : Order} {n k z g d e u v b : ℕ}
    (hn : 0<n) (hk : 0<k) (hp : Pair n (z^k) g d e u v)
    (hb : Box b ((3-g)*z^k) d e)
    (he : eqn s ((3-g)*z^k) e d) (check : scanFor s g n k b=true) : False := by
  obtain ⟨hg,hd,he',hne,prim⟩ := hp
  subst e
  unfold Box mx at hb
  have hu : u < width (b+2) n := by
    apply width_ok hn
    rw [←hd,pow_add]
    rcases hg with rfl|rfl <;> norm_num <;> omega
  have hv : v < width b n := width_ok hn (by omega)
  have hz : z < width b k := by
    apply width_ok hk
    rcases hg with rfl|rfl <;> norm_num at hb <;> omega
  have hgd : 0 < g^2 := by rcases hg with rfl|rfl <;> decide
  have hu' : u^n/g^2=d := by rw [←hd,Nat.mul_div_cancel_left _ hgd]
  have hc : (v^n).gcd d=1 := by rw [Nat.gcd_comm]; exact prim.2.2.2.2.2.1
  have hh := List.all_eq_true.mp check u (List.mem_range.mpr hu)
  have hd0 := prim.2.1.ne'
  have hdn : ¬2^b≤d := by omega
  simp only [verifyRow,hu'] at hh
  simp only [←hd,ne_eq,not_true_eq_false,hd0,hdn,or_self,ite_false] at hh
  have hbit : (intersect d (full ((b+n-1)/n)) (masks s g n k b)).testBit v=true := by
    apply intersect_keeps (full_keeps hv)
    intro m hm
    have hm' : 0<m := by
      have hpos : (moduli k).all (fun m => decide (0<m)) = true := by
        unfold moduli
        split <;> decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hpos m hm)
    exact ⟨hm', periodic_keeps hm' hv (accept_of_solution hc he hm')⟩
  have ht := checked_bit hh hbit
  have he0 := prim.2.2.1.ne'
  have hen : ¬2^b≤v^n := by omega
  simp only [test,he0,Ne.symm hne,hc,ne_eq,not_true_eq_false,hen,or_self,ite_false] at ht
  have hz1 : 1 ≤ z := by
    by_contra! hh'
    have hpos := prim.1
    rw [show z=0 by omega,zero_pow hk.ne',Nat.mul_zero] at hpos
    omega
  exact avoids_sound (fun i j hij => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hij k))
    hz1 hz (target_eq he).symm ht

theorem scan_all_sound {n k z g d e u v b : ℕ}
    (hn : 0<n) (hk : 0<k) (hp : Pair n (z^k) g d e u v)
    (hb : Box b ((3-g)*z^k) d e) (check : scanAll g n k b=true) : False := by
  simp only [scanAll,Bool.and_eq_true] at check
  rcases hp.prim.2.2.2.2.2.2 with h | h | h
  · exact scan_sound hn hk hp hb (s:=fifth) h check.1.2
  · exact scan_sound hn hk hp hb (s:=other) h check.2
  · exact scan_sound hn hk hp hb (s:=square) ((Nat.add_comm _ _).trans h) check.1.1

end FC.Diff
#print axioms FC.Diff.scan_sound
#print axioms FC.Diff.scan_all_sound
