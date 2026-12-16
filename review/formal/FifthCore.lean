import Bits

/-! Executable modular sieve for x², y⁵ and c, in all three orders. -/
set_option autoImplicit false
namespace FC.Fifth
open Bits

inductive Order where
  | square | fifth | other
  deriving Repr
open FC.Fifth.Order

def eqn (s : Order) (a b c : ℕ) : Prop :=
  match s with
  | square => b+c=a
  | fifth => a+c=b
  | other => a+b=c

def modular (s : Order) (m a b c : ℕ) : Bool :=
  match s with
  | square => decide ((b+c)%m=a)
  | fifth => decide ((a+c)%m=b)
  | other => decide ((a+b)%m=c)

def base (start i : ℕ) : ℕ := start + 8*i

def allowed (s : Order) (start m r i : ℕ) : Bool :=
  let b := (base start i)^5%m
  decide (m.gcd (b.gcd r)=1) &&
    (List.range m).any fun x => modular s m (x^2%m) b r

def mods : List ℕ := [64,9,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]

def table (k start : ℕ) (s : Order) : List Row :=
  rows mods fun m r => periodic k m (allowed s start m r)

def testCandidate (start c i : ℕ) : Bool :=
  let y := base start i
  if y=0 then true else pairOK (y^5) c

def rowOK (k start : ℕ) (t : List Row) (c : ℕ) : Bool :=
  checkBits (testCandidate start c) (intersect c (full k) t) 4096

def one (values : List ℕ) (k start : ℕ) (s : Order) : Bool :=
  let t := table k start s
  values.all (rowOK k start t)

def allSigns (values : List ℕ) (k start : ℕ) : Bool :=
  one values k start square && one values k start fifth && one values k start other

def scan (values : List ℕ) (k : ℕ) : Bool :=
  (List.range 8).all (allSigns values k)

-- Powers may repeat. This avoids a quadratic list deduplication.
def shortValues := powers 110 7 8
def longValues := powers 100 9 100

end FC.Fifth
