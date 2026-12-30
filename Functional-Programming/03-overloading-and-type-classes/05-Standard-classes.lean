import «Functional-Programming».«03-overloading-and-type-classes».Modules.Pos
import «Functional-Programming».«03-overloading-and-type-classes».Modules.NonEmptyList
import «Functional-Programming».«03-overloading-and-type-classes».Modules.PPoint


/- Standard Classes 

Arithmetic type classes for 
heterogeneous form. 
x + y : HAdd
x - y : HSub
x * y : HMul
x / y : HDiv
x % y : HMod
x ^ y : HPow
- x   : Neg 

Bitwise Operators

Bitwise operators are overloaded for
fixed width types like UInt8, UInt16, UInt32,
UInt64, USize

Because And and Or are taken already, the homogeneous
versions are AndOp and OrOp

x &&& y : HAnd
x ||| y : HOr
x ^^^ y : HXor
~~~x    : Complement
x >>> y : HShiftRight
x <<< y : HShiftLeft
-/

/- ### Equality and Ordering

BEq class is for Boolean equality, uses ==
  same as what you would expect from other languages

Propositional equality, uses =
  this is not a function, it is a statement
  and it admits a proof


Use BEq when a decision needs to be made
about whether two values are equal. and override
its use with type class BEq.beq instance
-/
#eval "abc" == "def" -- >>> false
#eval "Str".append "ing" == "String" -- >>> true


#eval (3 : Pos) == (4 : Pos)
/- >>>
failed to synthesize instance of type class
  BEq Pos

Hint: Adding the command `deriving instance BEq for Pos` may allow Lean to derive the missing instance.

Error code: lean.synthInstanceFailed
-/

/- Thus we define an instance of BEq type class for Pos
so that we can use boolean equality on this new datatype
-/
def Pos.beq : Pos → Pos → Bool
  | Pos.one, Pos.one => true
  | Pos.succ n, Pos.succ k => beq n k
  | Pos.succ _, Pos.one => false
  | Pos.one, Pos.succ _ => false

instance : BEq Pos where
  beq := Pos.beq

#eval (3 : Pos) == (4 : Pos) -- >>> false

/- When using lean as a it is best to stick to boolean
equality. But some propositions are decidable. in which
case they can be checked just like a boolean function.
The function that checks the prop is called the decision
procedure and returns evidence of the  truthy or falsity of 
the proposition.

the `if` in lean works with decidable propositions
-/

#check 2 < 4 -- >>> 2 < 4 : Prop
#check if 2 < 4 then 1 else 2 -- >>> if 2 < 4 then 1 else 2 : Nat
#eval if 2 < 4 then 1 else 2 -- >>> 1

/- Decidable propositions have an instance of the Decidable
type class which contains the decision procedure. 

The following are usually decidable, syntax,
desugaring, and type
class name are given.
x < y : LT.lt x y : LT
x ≤ y : LE.le x y : LE
x > y : LT.lt y x : LT
x ≥ y : LE.le y x : LE
-/

-- piggyback off of the Nat defs
instance : LT Pos where
  lt x y := LT.lt x.toNat y.toNat

instance : LE Pos where
  le x y := LE.le x.toNat y.toNat

/- These are currently not decidable, because lean
doesn't unfold the definitions of propositions when
synthesising. We fix this using `inferInstance` operator
-/

#eval decide ((2 : Pos) < (3 : Pos))
/- >>>
failed to synthesize instance of type class
  Decidable (2 < 3)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

Error code: lean.synthInstanceFailed
-/

instance {x : Pos} {y : Pos} : Decidable (x < y) :=
  (inferInstance : Decidable (x.toNat < y.toNat))

instance {x : Pos} {y : Pos} : Decidable (x ≤ y) :=
  (inferInstance : Decidable (x.toNat ≤ y.toNat))

#eval decide ((2 : Pos) < (3 : Pos)) -- >>> true

/- The type checker confirms that the defs of the proposition match.
So you cannot inferInstance for < with a ≤. For instance the following
crashes
-/

instance {x : Pos} {y : Pos} : Decidable (x < y) :=
  (inferInstance : Decidable (x.toNat ≤ y.toNat))
/- >>>
Type mismatch
  inferInstance
has type
  Decidable (x.toNat ≤ y.toNat)
but is expected to have type
  Decidable (x < y)
-/

/- Comparing values with <, ==, > can be inefficient. The internal
datastructure traversals can be quite large when performing a check.
some languages have compareTo methods that can be overridden to 
implement faster comparisons. These methods return a negative integer
if receiver is < arg, zero if equal, and positive if receiver > arg

Lean has a builtin inductive type that represents this instead of 
piggybacking the meaning of integers.
-/

inductive Ordering where
  | lt | eq | gt

/- The Ord type class can be overloaded to produce these comparisons.
-/

def Pos.comp : Pos → Pos → Ordering
  | Pos.one, Pos.one => Ordering.eq
  | Pos.one, Pos.succ _ => Ordering.lt
  | Pos.succ _, Pos.one => Ordering.gt
  | Pos.succ n, Pos.succ k => comp n k

instance : Ord Pos where
  compare := Pos.comp

/- In Situations where would use compareTo in another language,
use Ord.compare in lean.
-/

#eval Ord.compare (2 : Pos) (3 : Pos) -- >>> Ordering.lt
#eval Ord.compare (123 : Pos) (123 : Pos) -- >>> Ordering.eq



/- ### Hashing

Lean has a type class for hashing. If two values are equal under
BEq, then they should have the same hash
if x == y then hash x == hash y
if x ≠ y then hash x wont necessarily differ from hash y
-/

class Hashable (α : Type) where
  hash : α → UInt64

/- Standard lib contains mixHash : UInt64 → UInt64 → UInt64
used to combine hashes for different fields for constructor

A reasonable hash function for an inductive datatype can 
be written by assigning unique number to each constructor, then
mixing that number with the hashes of each field

e.g.
-/

def hashPos : Pos → UInt64
  | Pos.one => 0
  | Pos.succ n => mixHash 1 (hashPos n)

instance : Hashable Pos where
  hash := hashPos


/- Hashable instances for polymorphic types can use recursive
instance search

In the below the hashability of α is used to hash xs.head
and the hashing of the tail in itself uses the hashability of
α to hash the list
-/

instance [Hashable α] : Hashable (NonEmptyList α) where
  hash xs := mixHash (hash xs.head) (hash xs.tail)

/- Binary Trees use recursion, recursive instance search in impl
of BEq and Hashable
-/

inductive BinTree (α : Type) where
  | leaf : BinTree α
  | branch : BinTree α → α → BinTree α → BinTree α

def eqBinTree [BEq α] : BinTree α → BinTree α → Bool
  | BinTree.leaf, BinTree.leaf => true
  | BinTree.branch l x r, BinTree.branch l2 x2 r2 =>
    x == x2 && eqBinTree l l2 && eqBinTree r r2
  | _, _ => false

instance [BEq α] : BEq (BinTree α) where
  beq := eqBinTree

def hashBinTree [Hashable α] : BinTree α → UInt64
  | BinTree.leaf => 0
  | BinTree.branch left x right =>
    mixHash 1
      (mixHash (hashBinTree left)
        (mixHash (hash x)
          (hashBinTree right)))

instance [Hashable α] : Hashable (BinTree α) where
  hash := hashBinTree

/- ### Deriving Standard Classes 

Instances of things like BEq and Hashable are often tedious
to define by hand. Lean has a way to derive these instead.
This automatically constructs well behaved instances of
the type classes.

Two ways to derive, one way for structures or inductive types
is to add `deriving ` to the end of the type declaration 
followed by the type classes you want to derive.

For a type that is already defined a standalone deriving
command can be used.
-/

deriving instance BEq, Hashable for Pos
deriving instance BEq, Hashable for NonEmptyList

/- The following classes can be derived for

Inhabited
BEq
Repr
Hashable
Ord
-/


/- ### Appending 

Many datatypes have some sort of append operator
Appending two values is overloaded by HAppend 
type class. This is heterogeneous, but it inherits
from append in the homogeneous case
-/

class HAppend (α : Type) (β : Type) (γ : outParam Type) where
  hAppend : α → β → γ

instance : Append (NonEmptyList α) where
  append xs ys :=
    {head := xs.head, tail := xs.tail ++ ys.head :: ys.tail}

-- can define HAppend (NonEmptyList α) (List α) (NonEmptyList α)
-- similarly.

/- ### Functors 

A polymorphic type is a functor if it has an overload
for a function named map that transforms every element
contained in it by a function.

examples
-/

#eval Functor.map (· + 5) [1, 2, 3] -- >>> [6, 7, 8]
#eval Functor.map toString (some (List.cons 5 List.nil)) -- >>> some "[5]"

/- Because Functor.map is a long name, there is an infix
operator for mapping a function, namely <$>
-/

#eval (· + 5) <$> [1, 2, 3] -- >>> [6, 7, 8]

/- An instance of Functor for NonEmptyList
requires manual creation.
-/

instance : Functor NonEmptyList where
  map f xs := { head := f xs.head, tail := f <$> xs.tail }

instance : Functor PPoint where
  map f p := {x := f p.x, y := f p.y}


/- Definition of the Functor class uses a new thing,
default method definitions. Normally, a class
will specify some minimal set of overloadable operations
that make sense together. Then use polymorphic functions
with instance implicit arguments that build on
the overloaded operations to provide a larger
library of features. 

For example the function 
concat can concatenate non-empty lists whose
entries are appendable.
-/

def concat [Append α] (xs : NonEmptyList α) : α :=
  let rec catList (start : α) : List α → α
    | [] => start
    | (z :: zs) => catList (start ++ z) zs
  catList xs.head xs.tail

#eval concat {head := "here", tail := ["are", "some", "words"]}
-- >>> "herearesomewords"

/- for some classes there operations that can be more
efficiently implemented with knowledge of internals 
of a datatype.

For this we can provide a default method definition. This provides
default impl of a method in terms of the other methods

They are defined with a := in the class, see the functor def below
that has a default method for mapConst
-/

class Functor (f : Type → Type) where
  map : {α β : Type} → (α → β) → f α → f β

  mapConst {α β : Type} (x : α) (coll : f β) : f α :=
    map (fun _ => x) coll

/- f is a polymorphic type

map takes a function from type α → β
then an instance of the polymorphic type f
specified by α and returns an instance of f
specified by β

See below example of using map on List, for which
the instance of Functor is defined already.

- (α → β) = (Nat → Nat) and is the function (· + 2)
- f α = List Nat and is the collection to be mapped over
- f β = List Nat and is the type of the result of the map

-/

#eval Functor.map (· + 2) [1, 2, 3] -- >>> [3, 4, 5]

def natToString (n : Nat) : String :=
  ToString.toString n

/- Here α = Nat and β = String
-/
#eval natToString <$> [1, 2, 3] -- >>> ["1", "2", "3"]

/- So mapConst takes a constant (x : α) and a collection
which is an instance of a polymorphic type f specified
by β, (f β) and it maps to an (f α) by replacing every element
in the collection with the constant x
-/

#eval Functor.mapConst 1 [2, 3, 4] -- >>> [1, 1, 1]

/- This is a default method, a normal type class method
has a name and the type signature specified all after
the :

A default method resembles a more standard function
implementation with arguments : result types and a :=
followed by implementation piggybacking off of the map.

As such we can define Functor.map on a new collection
like NonEmptyList and then can use mapConst immediately
since it piggybacks all logic from the map instance.
-/

/- Just as when Hashable is not compatible with BEq
a Functor map instance that moves the data around
is considered buggy.

Functor instances should obey two rules.
1. Mapping the identity function should result in 
  the original argument. (Preservation under Identity map)
2. Mapping two composed functions should
  have the same effect as composing their
  mapping. (Composition Law)
-/
