-- Datatypes and Patterns

-- We saw how structures work
-- These are called `product types`
-- they are very "static", they just represent
-- a combination of independent pieces of data

-- Datatypes that allow choices are called sum types
-- Datatypes that include instances of themselves are recursive types
-- recursive sum types are inductive datatypes

-- Example: Bool is an inductive type
inductive MyBool where -- Defines the name of the type
  | false : MyBool -- Describe a constructor
  | true : MyBool -- Describe another constructor

-- Example: Nat as an inductive type
inductive MyNat where -- Defines the name of the type
  | zero : MyNat -- describes the constructor of zero
  | succ (n : MyNat) : MyNat -- describes the constructor of the successor

-- Pattern Matching
def isZero (n : MyNat) : MyBool :=
  match n with -- match is given `n` for destructuring
  | MyNat.zero => MyBool.true -- if n was constructed with MyNat.zero, return true
  | MyNat.succ _ => MyBool.false -- if n was constructed with MyNat.succ k for any k, return false

def aZero : MyNat := MyNat.zero
def aOne : MyNat := MyNat.succ MyNat.zero

#eval isZero aZero -- >>> MyBool.true
#eval isZero aOne -- >>> MyBool.false

def aTwo : MyNat := MyNat.succ aOne

def pred (n : MyNat) : MyNat :=
  match n with
  | MyNat.zero => MyNat.zero
  | MyNat.succ k => k

#eval pred aOne
#eval pred aTwo

-- Recursive Functions
def even (n : Nat) : Bool :=
  match n with
  | Nat.zero => true
  | Nat.succ k => not (even k)

#eval even 3
#eval even 4

-- Lean rejects a recursive function that cannot clearly be shown to always terminate

def plus (n k : Nat) : Nat :=
  match k with
  | Nat.zero => n
  | Nat.succ k' => Nat.succ (plus n k')

#eval plus 0 1
#eval plus 9 20

-- there is a lot more complicated stuff here, we are going to move on because 
-- I am bored of these technicalities

-- My own mini tests

inductive Color where
  | red
  | green
  | blue

#check Color.red -- >>> Color.red : Color


inductive RecursiveColor where
  | red : RecursiveColor
  | green : RecursiveColor
  | blue : RecursiveColor

#check RecursiveColor.red -- >>> RecursiveColor.red : RecursiveColor
