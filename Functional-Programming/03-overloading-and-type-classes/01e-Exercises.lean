/- Exercises for Positive Numbers -/

/-
Alternatively we can rep a positive as the succ of a nat.
Use the following structure
-/

structure Pos where
  succ :: -- its constructor is called succ
  pred : Nat -- it contains one Nat called pred

/- Define instances of Add, Mul, ToString, and OfNat 
for this version of Pos to be convenient-/

def one : Pos := Pos.succ 0
#eval one -- >>> { pred := 0 }

def three : Pos := Pos.succ 2
#eval three -- >>> { pred := 2 }

-- Add
def Pos.add : Pos → Pos → Pos
  | Pos.succ n, Pos.succ k => Pos.succ (n + k + 1)

instance : Add Pos where
  add := Pos.add

#eval one + three -- >>> { pred := 3 }, which is what four looks like as a Pos

-- Mul
def Pos.mul : Pos → Pos → Pos
  | Pos.succ n, Pos.succ k => Pos.succ (n * k + n + k)

instance : Mul Pos where
  mul := Pos.mul

-- def two : Pos := Pos.succ 1
-- #eval two * three -- >>> { pred := 5 } which is the Pos representation of 6

-- ToString

-- again, we piggyback of the toString definition of Nat
def Pos.toNat : Pos → Nat
  | Pos.succ n => n + 1

instance : ToString Pos where
  toString x := toString (x.toNat)

#eval three -- >>> 3

-- OfNat

instance : OfNat Pos (n + 1) where
  ofNat := Pos.succ n -- doesn't have to be recursive, since our construction of the structure is not recursive

def five : Pos := 5
#eval five -- >>> 5

/- Even Numbers

Define a datatype that represents Even numbers and then make instances of Add, Mul,
and ToString for it-/

inductive Even where
  | zero : Even
  | doubleSucc : Even → Even

def zero : Even := Even.zero
#eval zero -- >>> Even.zero

def four : Even := Even.doubleSucc (Even.doubleSucc Even.zero)
#eval four -- >>> Even.doubleSucc (Even.doubleSucc (Even.zero))

-- Add
def Even.add : Even → Even → Even
  | .zero, k => k
  | .doubleSucc n, k => Even.doubleSucc (n.add k)

instance : Add Even where
  add := Even.add

#eval four + four -- >>> Even.doubleSucc (Even.doubleSucc (Even.doubleSucc (Even.doubleSucc (Even.zero)))) the Even representation of 8

-- Mul
def Even.mul : Even → Even → Even
  | .zero, _ => Even.zero
  | .doubleSucc n, k => n.mul k + k + k

instance : Mul Even where
  mul := Even.mul

def two : Even := Even.doubleSucc Even.zero
#eval two * two -- >>> Even.doubleSucc (Even.doubleSucc (Even.zero))
#eval two * four -- >>> Even.doubleSucc (Even.doubleSucc (Even.doubleSucc (Even.doubleSucc (Even.zero))))

-- ToString

def Even.toNat : Even → Nat
  | .zero => 0
  | .doubleSucc n => 2 + n.toNat

instance : ToString Even where
  toString x := toString (x.toNat)

#eval zero -- >>> 0
#eval four -- >>> 4

-- We don't do OfNat because it requires something from the next section???
-- how mysterious

/- HTTP Requests 

HTTP request begins with identification of a HTTP method, such as GET or POST, 
along with a URI and a HTTP version. This returns a response.

Define an inductive type that represents an interesting subset
of HTTP methods and a structure that represents HTTP responses.

Responses should have a ToString instance. Use a type class to associate
different IO actions with each HTTP method and write a test harness as an IO
action that calls each method and prints the result.
-/

inductive HTTP where
  | GET
  | POST

structure Response where
  payload : String

-- Yeah ngl this one is hard, I skip
