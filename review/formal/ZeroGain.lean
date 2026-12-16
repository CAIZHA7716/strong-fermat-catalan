import ZeroGainSlots
import Local12
import SumComparison

/-! Zero-weight bounds used by the wide proof. For the first band of W
at 2, use only the isolated tests. For D at 2, the third slot contributes
zero as a separate one-layer test and is never counted a second time. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FC.Zero
open Gain
variable {g h : ℝ}

theorem J_half (h : ℝ) : J 2 0 (-h) = -max 0 (h-1/2) := by
  rw [J_zero (by norm_num)]
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem loss2_eq (h : ℝ) : Local24.loss2 h=max 0 (3*h-2)/6 := by
  simp only [Local24.loss2,max_def]
  split_ifs <;> linarith

theorem loss3_eq (h : ℝ) : Local24.loss3 h=5*h/18+max 0 (2*h-1)/9 := by
  simp only [Local24.loss3,max_def]
  split_ifs <;> linarith

theorem f_two (hh : 0≤h) (v : Valid f 2 0 (-h) g) :
    -Local24.loss2 h ≤ g := by
  obtain ⟨_,_,hm,s,hs⟩ := v
  have ha := Zero.segment s (by norm_num) (by norm_num) (by norm_num) f2a
    (fun _ q => s22 hh q)
  have hx := combine₁ s ha hs hm
  simp only [mass_f,off2] at hx
  rw [loss2_eq]
  linarith only [hx]

theorem f_three (hh : 0≤h) (v : Valid f 3 0 (-h) g) :
    -Local24.loss3 h ≤ g := by
  obtain ⟨_,_,hm,s,hs⟩ := v
  have ha := Zero.segment s (by norm_num) (by norm_num) (by norm_num) f3a
    (fun _ q => s22 hh q)
  have hb := Zero.segment s (by norm_num) (by norm_num) (by norm_num) f3b
    (fun _ q => s20 hh q)
  have hx := combine₂ s (by norm_num) (by norm_num) ha hb hs hm
  simp only [mass_f,off3] at hx
  rw [loss3_eq]
  linarith only [hx]

theorem w_two (hh : 0≤h) (v : Valid w 2 0 (-h) g) :
    -Local12.W₂ h ≤ g := by
  obtain ⟨_,_,hm,s,hs⟩ := v
  have ha := Zero.segment s (by norm_num) (by norm_num) (by norm_num) w2a
    (fun _ q => s12 hh q)
  have hb := Zero.segment s (by norm_num) (by norm_num) (by norm_num) w2b
    (fun _ q => s22 hh q)
  have hc := Zero.segment s (by norm_num) (by norm_num) (by norm_num) w2c
    (fun _ q => s21 (by decide) q (by norm_num))
  have hx := combine₃ s (by norm_num) (by norm_num) (by norm_num) ha hb hc hs hm
  simp only [mass_w,off2,J_half] at hx
  unfold Local12.W₂
  exact le_trans (le_of_eq (by ring)) hx

theorem w_three (hh : 0≤h) (v : Valid w 3 0 (-h) g) :
    -Local12.W₃ h ≤ g := by
  obtain ⟨_,_,hm,s,hs⟩ := v
  have ha := Zero.segment s (by norm_num) (by norm_num) (by norm_num) w3a
    (fun _ q => s1 (by decide) q)
  have hb := Zero.segment s (by norm_num) (by norm_num) (by norm_num) w3b
    (fun _ q => s21 (by decide) q (by norm_num))
  have hc := Zero.segment s (by norm_num) (by norm_num) (by norm_num) w3c
    (fun _ q => s20 hh q)
  have hx := combine₃ s (by norm_num) (by norm_num) (by norm_num) ha hb hc hs hm
  simp only [mass_w,j_h (by norm_num : (0:ℝ)<3)] at hx
  unfold Local12.W₃
  linarith only [hx]

theorem d4_two (v : Valid d4 2 (5/2) (1/2) g) :
    (2:ℝ)/5 ≤ g := by
  obtain ⟨_,_,hm,s,hs⟩ := v
  have ha := Zero.segment s (by norm_num) (by norm_num) (by norm_num) d42a
    (fun _ q => s21 (by decide) q (by norm_num))
  have hx := combine₁ s ha hs hm
  norm_num [mass_d4,J] at hx
  linarith only [hx]

theorem d4_three (v : Valid d4 3 0 (-(1/2)) g) :
    -(2:ℝ)/15 ≤ g := by
  obtain ⟨_,_,hm,s,hs⟩ := v
  have ha := Zero.segment s (by norm_num) (by norm_num) (by norm_num) d43a
    (fun _ q => s21 (by decide) q (by norm_num))
  have hb := Zero.segment s (by norm_num) (by norm_num) (by norm_num) d43b
    (fun _ q => s20 (by norm_num : (0:ℝ)≤1/2) q)
  have hc := Zero.segment s (by norm_num) (by norm_num) (by norm_num) d43c
    (fun _ q => s1 (by decide) q)
  have hx := combine₃ s (by norm_num) (by norm_num) (by norm_num) ha hb hc hs hm
  norm_num [mass_d4,J] at hx
  linarith only [hx]

theorem f3_two (hh : 0≤h) (v : Valid f3 2 0 (-h) g) :
    -(max 0 (3*h-2)+h)/8 ≤ g := by
  obtain ⟨_,_,hm,s,hs⟩ := v
  have ha := Zero.segment s (by norm_num) (by norm_num) (by norm_num) f32a
    (fun _ q => s22 hh q)
  have hb := Zero.segment s (by norm_num) (by norm_num) (by norm_num) f32b
    (fun _ q => s20 hh q)
  have hx := combine₂ s (by norm_num) (by norm_num) ha hb hs hm
  simp only [mass_f3,off2] at hx
  linarith only [hx]

theorem d5_two (_hh : 0≤h) (v : Valid d5 2 0 (-h) g) :
    -5/13*h+5/13*min h (1/2) ≤ g := by
  obtain ⟨_,_,hm,s,hs⟩ := v
  have ha := Zero.segment s (by norm_num) (by norm_num) (by norm_num) d52a
    (fun _ q => s21 (by decide) q (by norm_num))
  have hb := Zero.segment s (by norm_num) (by norm_num) (by norm_num) d52b
    (fun _ q => s21 (by decide) q (by norm_num))
  have hx := combine₂ s (by norm_num) (by norm_num) ha hb hs hm
  simp only [mass_d5,j_h (by norm_num : (0:ℝ)<2)] at hx
  linarith only [hx]

theorem d5_three (hh : 0≤h) (v : Valid d5 3 0 (-h) g) :
    -5/13*h+4/13*min h (1/3) ≤ g := by
  obtain ⟨_,_,hm,s,hs⟩ := v
  have ha := Zero.segment s (by norm_num) (by norm_num) (by norm_num) d53a
    (fun _ q => s21 (by decide) q (by norm_num))
  have hb := Zero.segment s (by norm_num) (by norm_num) (by norm_num) d53b
    (fun _ q => s20 hh q)
  have hc := Zero.segment s (by norm_num) (by norm_num) (by norm_num) d53c
    (fun _ q => s1 (by decide) q)
  have hx := combine₃ s (by norm_num) (by norm_num) (by norm_num) ha hb hc hs hm
  simp only [mass_d5,j_h (by norm_num : (0:ℝ)<3)] at hx
  linarith only [hx]

theorem activeD4 (v : Valid d4 2 (5/2) (1/2) g) :
    Local12.active2 Local12.Plan.dyadic 5 ≤ g := by
  norm_num [Local12.active2]
  exact d4_two v

theorem passiveD4 (c : ℕ) (v : Valid d4 3 0 (-(1/2)) g) :
    -Local12.loss₃ Local12.Plan.dyadic c ≤ g := by
  norm_num [Local12.loss₃]
  linarith only [d4_three v]

theorem octic (b c : ℕ)
    (v : Valid f3 2 0 (-(if c=0 then 3/2 else 1)) g) :
    Sums.lower8 2 b c ≤ g+1/4 := by
  have hh : (0:ℝ)≤(if c=0 then 3/2 else 1) := by split <;> norm_num
  simp only [Sums.lower8,ite_true]
  linarith only [f3_two hh v]

end FC.Zero
#print axioms FC.Zero.f_two
#print axioms FC.Zero.f_three
#print axioms FC.Zero.w_two
#print axioms FC.Zero.w_three
#print axioms FC.Zero.d4_two
#print axioms FC.Zero.d4_three
#print axioms FC.Zero.f3_two
#print axioms FC.Zero.d5_two
#print axioms FC.Zero.d5_three
#print axioms FC.Zero.octic
