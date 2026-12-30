/- Positive Numbers

In some applications it makes sense to not have zero.
-/

-- one might thing that we define the datatype to do this
inductive Pos : Type where
  | one : Pos
  | succ : Pos → Pos

-- this is not convenient
-- def seven : Pos := 7
/- >>>
failed to synthesize instance of type class
  OfNat Pos 7
numerals are polymorphic in Lean, but the numeral `7` cannot be used in a context where the expected type is
  Pos
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

Error code: lean.synthInstanceFailed
-/

-- we would currently have to use the constructors
def seven : Pos := Pos.succ (Pos.succ (Pos.succ (Pos.succ (Pos.succ (Pos.succ (Pos.one))))))

-- similarly addition and multiplication don't work easily
def fourteen : Pos := seven + seven
/- >>>
failed to synthesize instance of type class
  HAdd Pos Pos ?m.3

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

Error code: lean.synthInstanceFailed
-/

def fortyNine : Pos := seven * seven
/- >>>
failed to synthesize instance of type class
  HMul Pos Pos ?m.3

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

Error code: lean.synthInstanceFailed
-/


/- ### Classes and Instances 

Type classes consist of a name, some params and a collection of methods.

Parameters describe the types for which overloadable operations are being
defined, methods are the names and type signatures of the overloadable ops.
-/

-- To define addition
class Plus (α : Type) where -- class name "Plus", overloadable by Types
  plus : α → α → α -- method .plus which takes two of a type and returns something of that type

instance : Plus Nat where -- instance keywords to define instances of the class
  plus := Nat.add -- must define the method

-- colon after instance indicates that Plus Nat is a type

#eval Plus.plus (2 : Nat) (3 : Nat) -- >>> 5

def Pos.plus : Pos → Pos → Pos -- defining a function, we have the match on the two arguments remember the pattern matching definitions
  | Pos.one, k => Pos.succ k
  | Pos.succ n, k => Pos.succ (n.plus k)

-- making an instance of Class Plus for type Pos and setting the plus method accordingly
instance : Plus Pos where
  plus := Pos.plus
-- we now get recursive definition of addition for Pos

open Plus (plus) -- this opens the Plus namespace just for the plus method so we can skip the `Plus.`

#eval plus seven seven


/- ### Overloaded Addition 

the builtin addition operator is syntactic sugar for a tyoe class HAdd
short for heterogeneous addition; addition of things that might not
be the same type.

`x + y` is interpreted as `HAdd.hAdd x y`
HAdd is more complicated than we want to dive into atm.

Focus on Add for now. This is a simpler type class that doesn't allow
mixed type arguments. Lean libraries are set up so that instances of Add 
are found when searching for instances of HAdd where appropriate.

Thus we can use the + operator by defining an instance of the Add class
-/

instance : Add Pos where
  add := Pos.plus

#eval seven + seven

/- ### Conversion to strings

Another useful typeclass is ToString providing a standard way
of converting values to strings. For instance, IO.println uses
the ToString type class to convert things to strings to put in stdout
-/

/- One way to convert Pos to a string would be to reveal its inner
structure. This function takes a boolean that controls whether to add 
parentheses to the output string, and a positive number p-/
def posToString (atTop : Bool) (p : Pos) : String :=
  let paren s := if atTop then s else "(" ++ s ++ ")"
  match p with
  | Pos.one => "Pos.one"
  | Pos.succ n => paren s!"Pos.succ {posToString false n}"

instance : ToString Pos where
  toString := posToString true

#eval s!"There are {seven}."
-- >>> "There are Pos.succ (Pos.succ (Pos.succ (Pos.succ (Pos.succ (Pos.succ Pos.one)))))."

/- on the other hand, each pos has a corresp Nat that
would be very convenient to use.-/

def Pos.toNat : Pos → Nat
  | Pos.one => 1
  | Pos.succ n => n.toNat + 1

instance : ToString Pos where
  toString x := toString (x.toNat)

#eval s!"There are {seven}" -- >>> "There are 7"

/- Overloaded Multiplication 

Basically the same deal as before. there is HMul and a simpler Mul class.
-/

def Pos.mul : Pos → Pos → Pos
  | Pos.one, k => k
  | Pos.succ n, k => n.mul k + k

instance : Mul Pos where
  mul := Pos.mul

#eval seven * seven * (Pos.succ Pos.one) -- >>> 98


/- Literal Numbers 

It is inconvenient to have to write out the constructors for our Pos. One workaround
would be to make a function converting Nat → Pos. But this has downsides, what do we do
with input 0?
secondly, the user would have to call the function explicitly, thats a ballache.

There are three type classes used to overload numeric literals.
Zero, One, and OfNat
-/

-- Zero
class Zero (α : Type) where
  zero : α

-- One
class One (α : Type) where
  one : α

instance : One Pos where
  one := Pos.one

#eval (1 : Pos) -- >>> 1

/- OfNat 

natural number literals are interpreted using type class called OfNat
it takes two parameters.

(α : Type) is the type that we are going to overload the literal to
(_ : Nat) is the Natural number interpretation of the literal in questions
-/

class OfNat (α : Type) (_ : Nat) where
  ofNat : α

/- we see here that the second parameter is not a Type, it is an instance of a Nat
an instance of a type. This is allowed. For finite datatypes we can exhaustively
define the OfNat behavious.-/

-- the naturals less than 4
inductive LT4 where
  | zero | one | two | three

instance : OfNat LT4 0 where
  ofNat := LT4.zero

instance : OfNat LT4 1 where
  ofNat := LT4.one

instance : OfNat LT4 2 where
  ofNat := LT4.two

instance : OfNat LT4 3 where
  ofNat := LT4.three

#eval (3 : LT4) -- >>> LT4.three
#eval (4 : LT4)
/-
failed to synthesize instance of type class
  OfNat LT4 4
numerals are polymorphic in Lean, but the numeral `4` cannot be used in a context where the expected type is
  LT4
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

Error code: lean.synthInstanceFailed
-/

/- for pos we want it to work for any literal except zero -/

-- this is a little tricky
instance : OfNat Pos (n + 1) where -- we use the n + 1 here to allow this definition to work for any natural number that is a first order successor, i.e. for 1, 2, 3, ...
  ofNat := -- we are defining ofNat to be a function
    -- there is a recursive helper function here that maps Nat to Pos. 
    -- It takes a Nat and returns the (· + 1 : Pos), so (0 : Nat) → (1 : Pos), ...
    -- thus it is defined for every natural number input, mapping to every pos
    -- it is an enumeration of the positives via the naturals.
    let rec natPlusOne : Nat → Pos 
      | 0 => Pos.one
      | k + 1 => Pos.succ (natPlusOne k)

    -- call the helper of the n from the (n + 1) given
    natPlusOne n

#eval (8 : Pos) -- >>> 8
#eval (0 : Pos)
/- >>>
failed to synthesize instance of type class
  OfNat Pos 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Pos
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

Error code: lean.synthInstanceFailed
-/
