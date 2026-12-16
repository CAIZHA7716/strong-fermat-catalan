import Uniform24Power

/- Lift the ordinary 24-mark comparison to any denominator with
   nonzero valuations at least 13. Only the valuation threshold enters
   at the poles. The square and cube coordinates are unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace FC.Thirteen.Dual.Uniform
open Jet Fibre Refined Real Local24
variable {N a b q : ℕ} {t : ℤ}

theorem measured_deep {K E : Type} [Field K] [Field E] [CharZero K] {G : Quad → ℝ}
    (u : View K E q t N) (hq : q.Prime) (deep : Deep N)
    (hp : Primitive (a^2) (b^3) N) (ht : t.natAbs=b^3)
    (heq : ((N:ℤ)-t).natAbs=a^2)
    (pairs : Paired u.X) (cols : u.readings (b^3) G) :
    View.Measured (b^3) N q G u.adjust := by
  have ha : 0<a := Nat.pos_of_ne_zero (fun he => by have h := hp.1;simp [he] at h)
  have hb : 0<b := Nat.pos_of_ne_zero (fun he => by have h := hp.2.1;simp [he] at h)
  by_cases hC : N.factorization q=0
  · by_cases h₂ : q=2
    · subst q;exact u.dyadic hp.2.1 hp.2.2.1 ha ht heq hC pairs cols
    by_cases h₃ : q=3
    · subst q;exact u.at_three hb hp.2.2.1 ha ht heq hC pairs cols
    exact u.good hq h₂ h₃ hp.2.1 hp.2.2.1 ha ht heq hC (order_ge le_rfl b q) pairs cols
  exact u.poles hq hp.2.1 hp.2.2.1 ht hp.2.2.2.2.2.1 ((deep q).resolve_left hC)
    u.adjust_pos (u.zero_readings hq cols)

theorem admit_deep (deep : Deep N) (g : ATG.Principle)
    (hp : Primitive (a^2) (b^3) N) (ht : t.natAbs=b^3)
    (heq : ((N:ℤ)-t).natAbs=a^2) (hall : All24 t N) :
    Test.Admits (b^3) N (arch24 t N) (Fees.fee Fees.F) Test.t24 := by
  obtain ⟨L,s,z,w,X,W,pair,o,opp,sp⟩ := (g.twentyFour t (b^3) N).realization
  obtain ⟨raw,read⟩ := Spectral.select s z w (fun i : Quad => X i.1 i.2) Gain.f
    (fun q => menu24 ((b^3).factorization q)) (fun _ => False) pair
    Positive.supported_f (fun q => Choice.finite24 _) sp
  let v : Project24.System L t (b^3) N := ⟨z,w,pair,X,W,o,opp,s.p,s.v,s.normalized,
    s.positive,s.embeddings,s.emb,s.weight,s.nonneg,s.mass,raw⟩
  have h := Infinity24.all_raw hp ht heq v.pair v.roots hall v.normalized
    v.positive v.arch v.raw read.offSupport read.spectral
  have h₂ := deep 2
  refine Infinity24.admit_raw hp.2.2.1 (by omega)
    v.pair v.roots v.emb v.embeddings v.weight v.nonneg v.mass v.p v.row v.adjust
    (fun q hq l hl => (v.row_identity hp ht deep q (v.p.prime q hq) l hl).le)
    v.raw h ?_
  intro q hq l hl
  obtain ⟨E,inst,j,cols⟩ := read.onSupport q hq l hl
  let u : View L E q t N := ⟨v.v q l,v.normalized q (v.p.prime q hq) l hl,
    j,v.z,v.w,v.pair,v.W,v.X,v.roots⟩
  exact measured_deep u (G:=fun i => v.gain i q l) (v.p.prime q hq) deep hp ht heq
    v.pairs (fun i => (cols i).1)

theorem obtain_deep (deep : Deep N) (g : ATG.Principle)
    (hp : Primitive (a^2) (b^3) N) (ht : t.natAbs=b^3)
    (heq : ((N:ℤ)-t).natAbs=a^2) (hall : All24 t N) :
    Nonempty (Estimate (b^3) N localGain (amount24 t N)) := by
  have hh := admit_deep deep g hp ht heq hall
  have hr : TwentyFour (b^3) N t := Test.realize hh (fun _ hq _ _ _ => Test.test24 hq)
  have h₂ := deep 2
  apply transfer24 hp.2.2.1 (by omega)
  refine Fibre.assemble hr ?_
  intro q _
  apply ask24_bound _ (deep q)
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact dvd_mul_right _ _

end FC.Thirteen.Dual.Uniform
#print axioms FC.Thirteen.Dual.Uniform.obtain_deep
