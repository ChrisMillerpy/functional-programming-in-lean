-- Polymorphism

-- Functional Programming 'Polymorphism' refers to datatypes that take types
-- as arguments. OOP meaning for subclasses that can override base class doesn't apply

-- polymorphic point where the coords x, y can be of type α
structure PPoint (α : Type) where
  x : α
  y : α

-- use
def natOrigin : PPoint Nat :=
  { x := Nat.zero, y := Nat.zero }

#eval natOrigin -- >>> { x := 0, y := 0 }

-- definitions can also be polymorphic

def replaceX (α : Type) (point : PPoint α) (newX : α) : PPoint α :=
  { point with x := newX }

#check replaceX

#eval replaceX Nat natOrigin 3 -- >>> { x := 3, y := 0 }

-- replaceX takes a type as the first argument, but we don't have to have the
-- source of polymorphism be a type, it could be a datatype, e.g.

inductive Sign where
  | pos
  | neg

def posOrNegThree (s : Sign) :
    match s with 
    | Sign.pos => Nat 
    | Sign.neg => Int :=
  match s with
  | Sign.pos => (3 : Nat)
  | Sign.neg => (-3 : Int)

#check posOrNegThree
#eval posOrNegThree (Sign.neg) -- >>> -3
#eval posOrNegThree (Sign.pos) -- >>> 3


-- Linked Lists

-- Lean has a linked list inbuilt with special [] syntax

def primesUnder10 : List Nat := [2, 3, 5, 7]
#eval primesUnder10

-- under the hood this is an inductive type
inductive MyList (α : Type) where
  | nil : MyList α -- the constructor of an empty list
  | cons : α → MyList α → MyList α -- the constructor for a non-empty list

-- MyList.cons takes the head element α followed by the tail list to concatenate "link"
-- with. Thus...

def explicitPrimesUnder10 : MyList Nat :=
  MyList.cons 2 (MyList.cons 3 (MyList.cons 5 (MyList.cons 7 MyList.nil)))
#eval explicitPrimesUnder10

-- we can create a length function to show the length of a list such as the above

def length (α : Type) (xs : MyList α) : Nat :=
  match xs with
  | MyList.nil => Nat.zero
  | MyList.cons y ys => Nat.succ ( length α ys )

#check length
#eval length Nat explicitPrimesUnder10 -- >>> 4

-- notation of [] and :: can be used for brevity

-- def length (α : Type) (xs : MyList α) : Nat :=
--   match xs with
--   | [] => 0
--   | y :: ys => Nat.succ (length α ys)


-- Implicit Arguments

-- use {α : Type} instead of (α : Type) to make the Type α 'implicit'
-- This way we can use length like this, simpler, no need to provide the
-- type of the list elements

-- #eval length explicitPrimesUnder10

-- More Datatypes

-- Option for nullable values
-- usage: `Option Int`
#check Option -- A type
-- two constructors, `some` and `none`
#check some 5
#check none


-- Prod for cartesian product (like a 2-tuple)
-- usage: `Prod Int String`
#check Prod -- A structure
#check Prod Int Nat
#check Int × Nat -- `\times`
def myTuple : Int × String := (5, "Hello")
#eval myTuple

-- Sum for a variable that can be one of two types
#check Sum -- A type
#check Sum Int Nat
#check Int ⊕ Nat -- `\oplus`


-- Function suffixes for defining behaviour
-- List.head? - returns an Option type
-- List.head! - crashes on improper input
-- List.headD - returns default value
