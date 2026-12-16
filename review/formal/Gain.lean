import Euler

/-! A local isolated-gain certificate. The integrals are supplied in their
closed antiderivative form. A single rational lower bound replaces every
logarithm in each numerical test. No floating point and no native_decide. -/
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000
namespace FC.Gain

abbrev Segment := ℚ × ℚ × Bool
abbrev Profile := List Segment

def f : Profile := [(1,4,true)]
def w : Profile := [(1,6/5,false),(6/5,3,true),(3,4,false)]
def d4 : Profile := [(1,2,true),(2,4,false)]
def d5 : Profile := [(1,2,true),(2,5,false)]
def f3 : Profile := [(1,3,true)]

def mass (P : Profile) : ℚ :=
  (P.map fun I => (if I.2.2 then 2 else 1) * (1/I.1 - 1/I.2.1)).sum

def segment (c d w : ℚ) (I : Segment) : ℚ × ℚ :=
  let (a,b,k) := I
  let clip := fun t => min b (max a (t/w))
  if k then
    let l := clip d
    let r := clip (2*c-d)
    ((l*r/(a*b))^4,d*(1/l-1/r)+2*c*(1/r-1/b))
  else
    let t := clip c
    ((t^2/(a*b))^2,c*(1/t-1/b))

structure Term where
  X : ℚ
  Z : ℚ
  weight : ℚ
  R : ℚ

def charge (P : Profile) (c d w flag : ℚ) : Term :=
  if w=0 then ⟨1,0,0,mass P⟩ else
  let L := P.map (segment c d w)
  ⟨flag * (L.map Prod.fst).prod,(L.map Prod.snd).sum,w,mass P⟩

def short (P : Profile) (c d w : ℚ) := charge P c d w (3/4)
def long (P : Profile) (c d w : ℚ) := charge P c d w (1/12)
def axis (c d w : ℚ) := charge f3 c d w 1
def slope (c d w : ℚ) := charge f3 c d w (1/4)

noncomputable def value (t : Term) : ℝ :=
  ((t.Z:ℝ) + t.weight/4 * Real.log t.X) / t.R

def safe (t : Term) : ℚ := (t.Z+t.weight/4*(1-1/t.X))/t.R
abbrev Good (t : Term) := 0<t.X ∧ 0≤t.weight ∧ 0<t.R

theorem lower {t : Term} (h : Good t) : (safe t : ℝ) ≤ value t := by
  have h1 : 0<(t.X:ℝ) := by exact_mod_cast h.1
  have h2 : 0≤(t.weight:ℝ) := by exact_mod_cast h.2.1
  have h3 : 0<(t.R:ℝ) := by exact_mod_cast h.2.2
  unfold value safe
  push_cast
  exact div_le_div_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left (Fees.basic_log h1).1 (by positivity)) _) h3.le

theorem single {t : Term} {a : ℚ} (h : Good t ∧ a < safe t) :
    (a:ℝ) < value t := lt_of_lt_of_le (by exact_mod_cast h.2) (lower h.1)

theorem pair {s t : Term} {a b : ℚ} (h : Good s ∧ Good t ∧ a < (b+safe s+safe t)/2) :
    (a:ℝ) < ((b:ℝ)+value s+value t)/2 := by
  have hh : (a:ℝ) < ((b:ℝ)+(safe s:ℝ)+(safe t:ℝ))/2 := by exact_mod_cast h.2.2
  linarith only [hh,lower h.1,lower h.2.1]

noncomputable def avg (s t : Term) : ℝ := (value s+value t)/2
noncomputable def at3 (s t : Term) : ℝ := (1/2+value s+value t)/2

theorem avg_gt {s t : Term} {a : ℚ} (h : Good s ∧ Good t ∧ a < (safe s+safe t)/2) :
    (a:ℝ) < avg s t := by
  have h' := pair (a:=a) (b:=0) (s:=s) (t:=t) (by simpa using h)
  simpa [avg] using h'

theorem at3_gt {s t : Term} {a : ℚ} (h : Good s ∧ Good t ∧ a < (1/2+safe s+safe t)/2) :
    (a:ℝ) < at3 s t := by
  have h' := pair (a:=a) (b:=1/2) (s:=s) (t:=t) h
  simpa [at3] using h'

end FC.Gain
#print axioms FC.Gain.at3_gt
#print axioms FC.Gain.avg_gt
