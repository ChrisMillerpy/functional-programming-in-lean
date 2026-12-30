-- Functions and Definitions

-- defining variables with :=
-- := is for definitions
-- = is for equality checks
-- think of = vs == in python

def hello := "Hello"

#eval hello

-- best practice is to define the type of the variable as well
def typed_hello : String := "Typed Hello"

#eval typed_hello

-- functions are also defined by the def keyword
-- function name, followed by bracketed typed arguments 
-- followed by type of the output, then the function definition

def add1 (n : Nat) : Nat := n + 1

-- this function has type Nat -> Nat

#eval add1 6

def maximum (n : Nat) (m : Nat) : Nat :=
  if n > m then
    n
  else m

-- This one has type Nat -> Nat -> Nat
-- The first two Nats are the arguments, the final is the return type

#eval maximum 23 4

-- arguments of the same type can be co-located to the same bracket for ease
-- def maximum (n m : Nat) : Nat := ...

-- This returns the signiature of the function
#check add1 -- >>> add1 (n : Nat) : Nat
#check maximum -- >>> maximum (n m : Nat) : Nat

-- This returns the function's type, put the function name in (...)
#check (add1) -- >>> add1 : Nat → Nat
#check (maximum) -- >>> maximum : Nat → Nat → Nat

-- under the hood functions ALWAYS take 1 argument
-- multiple arguments is handled by currying
#check maximum -- >>> maximum (n m : Nat) : Nat
#check maximum 3 -- >>> maximum 3 : Nat → Nat
#check maximum 3 5 -- >>> maximum 3 5 : Nat


-- # Exercises

def joinStringsWith (a b c : String) : String :=
  String.append b (String.append a c)
#eval joinStringsWith ", " "one" "and another" -- >>> "one, and another"

#check joinStringsWith ": " -- Has type String → String → String

def volume (a b c : Nat) : Nat :=
    a * b * c

#eval volume 3 4 5


-- # Defining Types

def Str : Type := String
def aStr : Str := "This is a string."
#eval aStr

-- There is some nuance around overloading defining number literals
-- Don't really understand it tbh
def NaturalNumber : Type := Nat
def thirtyEight : NaturalNumber := 38
#eval thirtyEight

-- failed to synthesize instance of type class
--   OfNat NaturalNumber 38
-- numerals are polymorphic in Lean, but the numeral `38` cannot be used in a context where the expected type is
--   NaturalNumber
-- due to the absence of the instance above
--
-- Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
--
-- Error code: lean.synthInstanceFailed

-- resolution can be done two ways
-- Set the type of the RHS
def thirtyNine : NaturalNumber := (39 : Nat) 
#eval thirtyNine

-- use abbrev instead of def
abbrev N : Type := Nat
def forty : N := 40
#eval forty

-- There is a concept of a type being 'reducible', basically meaning
-- Lean will unfold that type during overload resolution
-- this has implication for compile time, since lots of reducible
-- types would lead to lots of unfolding
-- but alas, bit above my pay grade atm
