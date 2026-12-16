import Active12
import Local24

/-! The zero-weight estimates for the same five choices of comparison.
Use the weaker, separated estimate on W's (1,2) interval. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FC.Local12
open Plan

def h₂ (c : ℕ) : ℝ := if c=0 then 1 else
  max 0 ((if c%2=0 then 1 else 2)-((c:ℝ)-2)/6)

def h₃ (c : ℕ) : ℝ := if c=0 then 1/2 else max (1/2) (3/2-(c:ℝ)/6)

def W₂ (t : ℝ) : ℝ :=
  (t/2+max 0 (3*t-2)/2+max 0 (t-1/2))/(6*(5/4))

def W₃ (t : ℝ) : ℝ :=
  (t/2-min t (1/3)/12)/(5/4)

def loss₂ (p : Plan) (c : ℕ) : ℝ :=
  (if p=seven then W₂ (h₂ c) else Local24.loss2 (h₂ c)) -
    (if c=0 then 0 else 1/6)

def loss₃ (p : Plan) (c : ℕ) : ℝ :=
  if p=seven then W₃ (h₃ c)
  else if p=dyadic then (1/4-1/12)/(5/4)
  else Local24.loss3 (h₃ c)

def loss₀ (p : Plan) (c : ℕ) : ℝ :=
  if c=0 then 0 else (if p=seven then 2/5 else 1/2) * max 0 (1-(c:ℝ)/6)

def mu (p : Plan) (c : ℕ) := if c=5 then μ p else 0

theorem mu_pos (p : Plan) (c : ℕ) : 0 ≤ mu p c := by
  unfold mu
  split
  · exact (positive p).2.2
  · exact le_rfl

theorem depth₂ {c : ℕ} (hc : 6≤c) : h₂ c ≤ 7/6 := by
  simp only [h₂,ite_eq_right (show c≠0 by omega)]
  apply max_le (by norm_num)
  by_cases h : c=6
  · subst c;norm_num
  have h7 : (7:ℝ) ≤ c := by exact_mod_cast (show 7≤c by omega)
  split <;> linarith only [h7]

theorem depth₃ {c : ℕ} (hc : 6≤c) : h₃ c = 1/2 := by
  have h : (6:ℝ) ≤ c := by exact_mod_cast hc
  simp only [h₃,ite_eq_right (show c≠0 by omega)]
  exact max_eq_left (by linarith only [h])

theorem penalty₂ (p : Plan) {c : ℕ} (hc : c=0 ∨ 5≤c) :
    loss₂ p c ≤ mu p c + L₂ p := by
  rcases hc with rfl|hc
  · cases p <;> norm_num [loss₂,L₂,mu,h₂,W₂,Local24.loss2]
  by_cases h : c=5
  · subst c
    cases p <;> norm_num [loss₂,mu,μ,L₂,h₂,W₂,Local24.loss2]
  have h7 := depth₂ (show 6≤c by omega)
  have h0 : c≠0 := by omega
  have hF : Local24.loss2 (h₂ c) ≤ 1/4 := by
    apply max_le (by norm_num)
    linarith only [h7]
  have hW : W₂ (h₂ c) ≤ 4/15 := by
    have h1 : max 0 (3*h₂ c-2) ≤ 3/2 := max_le (by norm_num) (by linarith only [h7])
    have h2 : max 0 (h₂ c-1/2) ≤ 2/3 := max_le (by norm_num) (by linarith only [h7])
    unfold W₂
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<6*(5/4))]
    linarith only [h1,h2,h7]
  simp only [loss₂,h0,ite_false]
  split <;> linarith only [hW,hF,(positive p).1,mu_pos p c]

theorem penalty₃ (p : Plan) {c : ℕ} (hc : c=0 ∨ 5≤c) :
    loss₃ p c ≤ mu p c + L₃ p := by
  rcases hc with rfl|hc
  · cases p <;> norm_num [loss₃,mu,L₃,h₃,W₃,Local24.loss3]
  by_cases h : c=5
  · subst c
    cases p <;> norm_num [loss₃,mu,μ,L₃,h₃,W₃,Local24.loss3]
  have he := depth₃ (show 6≤c by omega)
  cases p <;> norm_num [loss₃,mu,h,L₃,he,W₃,Local24.loss3]

theorem penalty₀ (p : Plan) {c : ℕ} (hc : c=0 ∨ 5≤c) :
    loss₀ p c ≤ mu p c := by
  rcases hc with rfl|hc
  · norm_num [loss₀,mu]
  by_cases h : c=5
  · subst c;cases p <;> norm_num [loss₀,μ,mu]
  have h6 : (6:ℝ)≤c := by exact_mod_cast (show 6≤c by omega)
  simp only [loss₀,ite_eq_right (show c≠0 by omega),
    max_eq_left (show 1-(c:ℝ)/6 ≤ 0 by linarith),mul_zero]
  exact mu_pos p c

def localGain (p : Plan) (q b c : ℕ) : ℝ :=
  if b=0 then
    if q=2 then -loss₂ p c else if q=3 then -loss₃ p c else -loss₀ p c
  else if q=2 then active2 p b
  else if q=3 then line p (three p) b else line p (regular p) b

theorem local_bound (p : Plan) {q b c : ℕ}
    (hb : b=0 ∨ start p≤b) (hc : c=0 ∨ 5≤c) (he : q=2 → eligible p b) :
    rate p * b ≤ localGain p q b c + mu p c +
      (if q=2 then L₂ p else 0) + (if q=3 then L₃ p else 0) := by
  by_cases h : b=0
  · subst b
    simp only [localGain,ite_true,Nat.cast_zero,mul_zero]
    split_ifs <;> first | omega | linarith only [penalty₂ p hc,penalty₃ p hc,penalty₀ p hc,
      (positive p).1,(positive p).2.1]
  have h1 := hb.resolve_left h
  simp only [localGain,h,ite_false]
  by_cases h2 : q=2
  · subst q
    norm_num
    linarith only [good2 p h1 (he rfl),mu_pos p c]
  rw [ite_eq_right h2,ite_eq_right h2]
  split <;> linarith only [good3 p h1,good p h1,mu_pos p c]

end FC.Local12
#print axioms FC.Local12.local_bound
