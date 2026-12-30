import «Functional-Programming».«03-overloading-and-type-classes».Modules.Pos
import «Functional-Programming».«03-overloading-and-type-classes».Modules.NonEmptyList
import Lean


/- Coercions

Rules for automatically converting between types
-/

/- ### Strings and Paths

Lean has a defined coercion from string to filepath
so this is not necessary to implement.
-/

#check (IO.FS.readFile)
/- >>> IO.FS.readFile : System.FilePath → IO String

Expects a System.FilePath but it can be used with a String 
directly because of this coercion
-/

def fileDumper : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  stdout.putStr "Which file? "
  stdout.flush
  let f := (← stdin.getLine).trimAscii.copy
  stdout.putStrLn s!"'The file {f}' contains:"
  stdout.putStrLn (← IO.FS.readFile f)

/-
✘ 1 XXXX lean --run 03-overloading-and-type-classes/06-Coercions.lean
IO.FS.readFile : System.FilePath → IO String
Which file? 03-overloading-and-type-classes/06-Coercions.lean
'The file 03-overloading-and-type-classes/06-Coercions.lean' contains:
/- Coercions

Rules for automatically converting between types
-/

/- ### Strings and Paths

Lean has a defined coercion from string to filepath
so this is not necessary to implement.
-/

#check (IO.FS.readFile)
/- >>> IO.FS.readFile : System.FilePath → IO String

Expects a System.FilePath but it can be used with a String 
directly because of this coercion
-/

def fileDumper : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  stdout.putStr "Which file? "
  stdout.flush
  let f := (← stdin.getLine).trimAscii.copy
  stdout.putStrLn s!"'The file {f}' contains:"
  stdout.putStrLn (← IO.FS.readFile f)

def main : IO Unit := do
  fileDumper
-/





/- ### Positive Numbers 

Every positive number corresponds to a natural
-/

#check (1 : Pos).toNat -- >>> Pos.toNat 1 : Nat
#eval (1 : Pos).toNat -- >>> 1

/- List.drop removes a prefix of a list. Elements from
the start. But we cannot use a Pos for this currently
-/

#eval [1, 2, 3, 4].drop (2) -- >> [3, 4]
#eval [1, 2, 3, 4].drop (2 : Pos)
/- >>>
Application type mismatch: The argument
  2
has type
  Pos
but is expected to have type
  Nat
in the application
  List.drop 2
-/

/-The maker of List.drop did not make it the method 
of a type class, so this cannot be overridden by
making an instance.

Instead we use the type class Coe to describe this coercion
-/

class Coe (α : Type) (β : Type) where
  coe : α → β

instance : Coe Pos Nat where
  coe x := x.toNat

#eval [1, 2, 3, 4].drop (2 : Pos) -- >>> [3, 4]
#check [1, 2, 3, 4].drop (2 : Pos)
/- >>> List.drop (Pos.toNat 2) [1, 2, 3, 4] : List Nat

This shows the instance search for Coe Pos Nat behind the scenes
substituted this coercion.
-/



/- ### Chaining Coercions

Lean can attempt to assemble a coercion from a 
chain of smaller coercions.

E.g. there is a coercion Nat → Int already defined
and because of that and our Pos → Nat lean is
able to go Pos → Int
-/

-- no error !!!
def oneInt : Int := Pos.one


/- Lean compiler will not get stuck in precense
of circular coercions.

e.g.
-/

inductive A where
  | a

inductive B where
  | b

instance : Coe A B where
  coe _ := B.b

instance : Coe B A where
  coe _ := A.a

instance : Coe Unit A where
  coe _ := A.a


/- recall () is the constructor for Unit.unit
So this is defining a variable called
`coercedToB` of type B which is made from a Unit

By the above we see that Unit → A Coe is defined
and A → B Coe is defined, so 
Unit → A → B is possible and thus no error
occurs below.
-/

def coercedToB : B := ()

-- to make the readout nicer
deriving instance Repr for B

#eval coercedToB -- >>> B.b

/- Option type can be used leniently because of a coercion
that is predefined from any α → Option α so that
we can say x and lean knows to make it `some x`
-/

def List.last? : List α → Option α
  | [] => none -- empty list => none
  | [x] => x -- single elt list => some x
  | _ :: x :: xs => last? (x :: xs) -- multi elt list => some (last? tail)

#eval [1, 2, 3].last? -- >>> some 3


-- can chain so that nestings don't require multiple some

def perhapsPerhapsPerhapsString : Option (Option (Option String)) := "Here is the string"
#eval perhapsPerhapsPerhapsString -- >>> some (some (some "Here is the string"))

/- Coercions are only activated automatically when mismatch
between inferred type and imposed type occurs.
-/

def perhapsPerhapsPerhapsNat : Option (Option (Option Nat)) := 392
/- >>> failed to synthesize instance of type class
  OfNat (Option (Option (Option Nat))) 392
numerals are polymorphic in Lean, but the numeral `392` cannot be used in a context where the expected type is
  Option (Option (Option Nat))
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

Error code: lean.synthInstanceFailed


to resolve, we must explicitly declare the 392 a Nat
-/

def pPPNat : Option (Option (Option Nat)) := (392 : Nat)
#eval pPPNat -- >>> some (some (some 392))

/- We can use ↑ `\u` to manually insert coercions. Sometimes
this helps ensure Lean finds right instances.
-/


/- ### Non-Empty Lists and Dependent Coercions

Coercing Nat to Int makes sense because any Nat
can be expressed sensibly as an Int.

Likewise we can represent any NonEmptyList as a List
sensibly, thus a coercion from former to latter makes
sense and allows NonEmptyLists to use entire List API
-/

instance : Coe (NonEmptyList α) (List α) where
  coe
    | {head := x, tail := xs} => x :: xs

/- The reverse coercion would not be well defined
since what would ([] : List) be mapped to as a 
NonEmptyList?

Can work around this by using a dependant coercion
These allow coercions from one type to another
dependant on which particular value is being coerced

The CoeDep type class does this for us.
-/

-- class CoeDep (α : Type) (x : α) (β : Type) where
--   coe : β

/- Making the dependant coercion from List to NonEmptyList

We have to write the implicits because some setting is turned
on (I presume by default) that refuses to make automatic implicits
for multiple character variable names.
-/

instance {α : Type} {x : α} {xs : List α} : CoeDep (List α) (x :: xs) (NonEmptyList α) where
  coe := {head := x, tail := xs}


/- ### Coercing to Types

In Maths, common to have a concept consisting of
a set with an addition structure.

a monoid is a set S, an element s ∈ S, and an associative
binary operator on S, s.t. s is neutral on left and right
of operator. I think that means that the particular s is 
the identity. 

So given (S, s, ·) a monoid,
· : S × S → S
∀ p ∈ S, s · p = p · s = p.

S is the carrier set

e.g. (ℕ, 0, +) forms a monoid
e.g. (ℕ, 1, ×) forms a monoid

Monoids are frequent in FP

Lists the empty list and the append operator form
a monoid. since [] ++ list = list ++ [] = list
-/

structure Monoid where
  Carrier : Type
  neutral : Carrier
  op : Carrier → Carrier → Carrier

def natMulMonoid : Monoid :=
  {Carrier := Nat, neutral := 1, op := (· * ·)}

def natAddMonoid : Monoid :=
  {Carrier := Nat, neutral := 0, op := (· + ·)}

def listMonoid (α : Type) : Monoid :=
  {Carrier := List α, neutral := [], op := List.append}

/- Given a monoid, can write a foldMap function that,
in a single pass, transforms entries of a list
into the monoid's carrier set and then combines
using the monoids operation.
-/

def foldMap (M : Monoid) (f : α → M.Carrier) (xs : List α) :=
  let rec go (soFar : M.Carrier) : List α → M.Carrier
    | [] => soFar
    | y :: ys => go (M.op soFar (f y)) ys

  go M.neutral xs

/-
So if we used the natMulMonoid and provided a list of Pos
and a function like Pos.toNat we can demonstrate this

This converts every elt of the List Pos to a natural and then
combines them using the Natural Multiplication Operation
-/

#eval foldMap natMulMonoid Pos.toNat ([1, 2, 3, 4] : List Pos) -- >>> 24
-- Since (1 : M.neutral) * 1 * 2 * 3 * 4 = 24

/- Monoids are a structure of three separate pieces, but commonly
we refer to the monoids name to refer to its Carrier set. 

Thus the following makes sense:
Let A be a monoid and x,y ∈ A. Meaning x,y ∈ A.Carrier

We can encode this in lean using a CoeSort from the monoid to 
its carrier set. Target of the coercion must be a sort, namely
a Type or a Prop. Term `sort` in Lean refers to these types that
classify other types.

Type classifies types that themselves classify data
Prop classifies propositions that themselves classift
  evidence of their truth

  Type classifies types that themselves classify data
  Prop classifies propositions that themselves classift
    evidence of their truth.

CoeSort is used when something other than a sort is 
provided in the context that a sort is required.
-/

instance : CoeSort Monoid Type where
  coe m : m.Carrier

/- with this coercion the definition of the foldMap function
becomes clearer. as the ceremony of M.Carrier is removed
-/


def foldMap (M : Monoid) (f : α → M) (xs : List α) :=
  let rec go (soFar : M) : List α → M
    | [] => soFar
    | y :: ys => go (M.op soFar (f y)) ys

  go M.neutral xs

/- Another example of CoeSortis used to bridge gap between
Bool and Prop. Lean's `if` expects the expression to be a 
decidable Prop rather than a Bool. Programs do need to 
be able to branch on Booleans though, instead of two kinds
of if statement lean has a coercion from Bool to Prop.

The below shows this CoeSort instance. So this coercion
transforms Booleans to Propositions that the boolean expression
is true. i.e. (a == b : Bool) → ((a == b) = true : Prop)
-/

instance : CoeSort Bool Prop where
  coe b := b = true

def a : Nat := 1
def b : Nat := 2

#check (a == b) -- >>> a == b : Bool
#eval (a == b) -- >>> false

#check CoeSort.coe (a == b) -- >>> CoeSort.coe (a == b) : Prop
#eval CoeSort.coe (a == b)
/- >>> failed to synthesize
  Decidable (CoeSort.coe expr)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.

tedious reasons why this doesn't work
-/


/- ### Coercing to Functions

Sometimes we have a function along with some extra information
about it, for instance a function and a name to show in logs
or some configuration data.

CoeFun type class transforms values from non-function types
to function types. Two parameters, first is the type whose
value should be transformed to functions. second is output
parameter that determines exactly which function type is
targeted

The second parameter is itself a function that computes a type.
This feels ceremonially indirect. Why make a function that returns
the target function signature / type instead of just having the 
signature provided directly? I guess this allows the result
to depend on the Type of the argument itself?
-/

class CoeFun (α : Type) (makeFunctionType : outParam (α → Type)) where
  coe : (x : α) → makeFunctionType x

/- e.g. we can represent a function that adds a constant amount
to its argument as a wrapper around that amount.

Adder is a wrapper around the amount to add.
without the CoeFun instance the #eval fails
-/

structure Adder where
  howMuch : Nat

def add5 : Adder := ⟨5⟩

#eval add5 3
/- >>> Function expected at
  add5
but this term has type
  Adder

Note: Expected a function because this term is being applied to the argument
  3
-/

/- We make the CoeFun Adder instance which coerces an Adder
into a function from Naturals to Naturals. So the First argument
is the type of thing we are coercing; Adder. and the second argument
is a function that takes one type input and maps to the return type.
-/

instance : CoeFun Adder (fun _ => Nat → Nat) where
  coe a := (· + a.howMuch)

#eval add5 3 -- >>> 8

/- e.g. that demonstrates the need for this function 
design in the CoeFun type class.

We make an Type to represent JSON values
-/

inductive JSON where
  | true : JSON -- true
  | false : JSON -- false
  | null : JSON -- null
  | string : String → JSON -- function for encoding string to json
  | number : Float → JSON -- f* for encoding number to json
  | object : List (String × JSON) → JSON -- function for taking a list of string json pairs to a json, so this allows encoding of the {...} object in the json
  | array : List JSON → JSON -- This allows for passing a list into the JSON

/- This is a structure that tracks the type it is serializing along with
the code for performing the serialization.
-/
structure Serializer where
  Contents : Type
  serialize : Contents → JSON

/- A serializer for strings need only wrap the string in a JSON.string constructor
-/
def Str : Serializer :=
  { Contents := String,
    serialize := JSON.string
  }

/- viewing JSON serializers as functions that serialize their
args requires a CoeFun to extract the serializer.

Here you see that without the second outParam being a function
from the Type to the output function Type, we cannot write one
CoeFun instance that works for all serializers, since there would
be no way to know the functions input Type unless we inspec
the input itself to read the first value
-/

instance : CoeFun Serializer (fun s => s.Contents → JSON) where
  coe s := s.serialize

/- Function for taking a title and a serializer with some
contents to a JSON.
-/
def buildResponse (title : String) (R : Serializer)
    (record : R.Contents) : JSON :=
  JSON.object [
    ("title", JSON.string title),
    ("status", JSON.number 200),
    ("record", R record) -- this is the line that uses our CoeFun
  ]

/- Looking at this from the perspective of someone 
using this buildResponse function but who did not implement
the JSON object or the Serializer themselves. You just need to know
that there exists something called Str that serializes strings.
Then you can bang in the Serializer and the String to serialize,
equivalently could imagine Num is defined to serialize numbers,
and we could provide that serializer and the number.

Admittedly this is actually not a big win for this imagined user

The bigger win is imagining someone who hasn't implemented JSON or Serializer
themselves but wants to make a buildResponse function.
Because we coerce the Serializer to its serializing function this person
doesn't need to know which value of the Serializer object to access to get
the serialising function. Albeit, this seems a small win in and of itself
because they still need to know R.Contents contains the Type that the 
Serializer is built for.
-/
#eval buildResponse "Functional Programming in Lean" Str "Programming is fun!"
/- >>> 
JSON.object
  [("title", JSON.string "Functional Programming in Lean"),
   ("status", JSON.number 200.000000),
   ("record", JSON.string "Programming is fun!")]
-/


/- ### JSON as a String
We can write a JSON → String converter that makes output
JSON objects easier to read.

We can make a function that cleans up trailing zeros on the numbers
-/

#eval (5 : Float).toString -- >>> "5.000000"

def dropDecimals (numString : String) : String :=
  if numString.contains '.' then -- if we have a decimal
    let noTrailingZeros := numString.dropEndWhile (· == '0') -- remove trailing zeros
    /- if the final value of the result is a '.' then we drop it
    to turn something like 24. → 24 and 540. → 540
    -/
    (noTrailingZeros.dropEndWhile (· == '.')).copy
  else -- no decimal point, so we do nothing: 123 → 123
    numString

#eval dropDecimals (5 : Float).toString -- >>> "5"

/- Make a helper now that appends a list of strings with
a separator.
-/

-- In Standard library this is String.intercalate
#check String.intercalate

def String.separate (sep : String) (strings : List String) : String :=
  match strings with
  | [] => "" -- return empty string if we have an empty list
  | x :: xs => String.join (x :: xs.map (sep ++ ·))
    /- ["Hello", "World!"] → String.join (["Hello", "<sep>World!"]) → "Hello<sep>World!"
    -/

partial def JSON.asString (val : JSON) : String :=
  match val with
  | true => "true"
  | false => "false"
  | null => "null"
  | string s => "\"" ++ Lean.Json.escape s ++ "\""
  | number n => dropDecimals n.toString
  | object members =>
    let memberToString mem :=
      "\"" ++ Lean.Json.escape mem.fst ++ "\": " ++ asString mem.snd
    "{" ++ ", ".separate (members.map memberToString) ++ "}"
  | array elements =>
    "[" ++ ", ".separate (elements.map asString) ++ "]"

#eval (buildResponse "Functional Programming in Lean" Str "Programming is fun!").asString
