import Integrate

/-! Connect the rational encoding in Gain to the integral of the
one- and two-slot branches on an arbitrary finite positive profile. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FC.Gain
open Real MeasureTheory intervalIntegral

def Admissible (P : Profile) := ∀ I ∈ P, 0<I.1 ∧ I.1≤I.2.1

def piece (c d u : ℝ) (I : Segment) : ℝ :=
  if I.2.2 then ∫ x in (I.1:ℝ)..(I.2.1:ℝ), I₂ c d u x/x^2
  else ∫ x in (I.1:ℝ)..(I.2.1:ℝ), I₁ c u x/x^2

def area (P : Profile) (c d u : ℝ) := (P.map (piece c d u)).sum

def paid (P : Profile) (c d u flag : ℝ) :=
  (area P c d u + u/4*log flag) / (mass P : ℝ)

theorem piece_exact (I : Segment) {c d u : ℚ}
    (hi : 0<I.1 ∧ I.1≤I.2.1) (hd : d≤c) (hu : 0<u) :
    0 < ((segment c d u I).1 : ℝ) ∧
    piece c d u I = ((segment c d u I).2 : ℝ) + u/4*log (segment c d u I).1 := by
  obtain ⟨a,b,k⟩ := I
  change 0<a ∧ a≤b at hi
  have ha : 0<(a:ℝ) := by exact_mod_cast hi.1
  have hab : (a:ℝ)≤b := by exact_mod_cast hi.2
  have hb := ha.trans_le hab
  have hw : 0<(u:ℝ) := by exact_mod_cast hu
  have hdc : (d:ℝ)≤c := by exact_mod_cast hd
  have hp (s : ℝ) : 0 < min (b:ℝ) (max (a:ℝ) s) := ha.trans_le (clip_le hab).1
  cases k
  · simp only [segment,piece,Bool.false_eq_true,ite_false]
    push_cast
    have ht := hp ((c:ℝ)/u)
    constructor
    · positivity
    rw [int_one ha hab hw,log_pow]
    unfold clipped
    push_cast
    ring
  · simp only [segment,piece,ite_true]
    push_cast
    have ht := hp ((d:ℝ)/u)
    have hs := hp ((2*(c:ℝ)-d)/u)
    constructor
    · positivity
    rw [int_two ha hab hdc hw,log_pow]
    unfold clipped
    push_cast
    ring

theorem area_exact (P : Profile) {c d u : ℚ} (hp : Admissible P)
    (hd : d≤c) (hu : 0<u) :
    let L := P.map (segment c d u)
    0 < ((L.map Prod.fst).prod : ℝ) ∧
    area P c d u = ((L.map Prod.snd).sum : ℝ) + u/4*log (L.map Prod.fst).prod := by
  unfold area
  induction P with
  | nil => simp
  | cons I P ih =>
    have h := piece_exact I (hp I (by simp)) hd hu
    have e := ih (fun J hJ => hp J (List.mem_cons_of_mem _ hJ))
    dsimp only at e ⊢
    simp only [List.map_cons,List.prod_cons,List.sum_cons,Rat.cast_mul,Rat.cast_add]
    constructor
    · exact mul_pos h.1 e.1
    rw [h.2,e.2,log_mul h.1.ne' e.1.ne']
    ring

theorem area_zero (P : Profile) {c d : ℝ} (hd : 0≤d) (hc : d≤c) :
    area P c d 0=0 := by
  have h1 : 0≤c := hd.trans hc
  have h2 : 0≤2*c := by positivity
  have hz (I : Segment) : piece c d 0 I=0 := by
    simp [piece,I₁,I₂,min_eq_left h1,min_eq_left (le_min hd h2)]
  simp [area,show piece c d 0 = fun _ => 0 from funext hz]

theorem value_integral (P : Profile) {c d u flag : ℚ} (hp : Admissible P)
    (hd : d≤c) (hu : 0≤u) (hf : 0<flag) (hz : u=0 → 0≤d) :
    value (charge P c d u flag) = paid P c d u flag := by
  unfold paid value charge
  rcases hu.eq_or_lt with he|h
  · subst u
    have ha : 0≤(d:ℝ) := by exact_mod_cast hz rfl
    have hb : (d:ℝ)≤c := by exact_mod_cast hd
    simp [area_zero P ha hb]
  have e := area_exact P hp hd h
  have hf' : 0<(flag:ℝ) := by exact_mod_cast hf
  simp only [h.ne',ite_false,Rat.cast_mul]
  rw [log_mul hf'.ne' e.1.ne',e.2]
  ring

end FC.Gain
#print axioms FC.Gain.value_integral
