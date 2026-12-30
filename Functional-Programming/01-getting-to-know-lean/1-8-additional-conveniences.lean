-- Additional Conveniences


-- Automatic Implicit Parameters


-- We started with this length function
-- mandatory first parameter of the type
def length1 (α : Type) (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | y :: ys => Nat.succ (length1 α ys)

-- We made the type implicit with {...}
def length2 {α : Type} (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | y :: ys => Nat.succ (length2 ys)

-- Can go a step further to use automatic implicit parameters
-- drop the {α : Type} and just mentioning it elsewhere will
-- make lean figure it out if it can
def length3 (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | y :: ys => Nat.succ (length3 ys)

#eval length1 Nat ([1, 2, 3] : List Nat)
#eval length2 ([1, 2, 3] : List Nat)
#eval length3 ([1, 2, 3] : List Nat)



-- Pattern Matching Definitions

-- often you def a func that takes an argument and then immediately
-- match on it. There are two adjustments to make
-- `def length (xs : List α) : Nat :=` --> `def length : List α -> Nat`
def length4 : List α → Nat
  | [] => 0
  | _ :: ys => Nat.succ (length4 ys)

#eval length4 ([1, 2, 3])

-- can be done with multiple input functions using comma to separate the terms
-- this function takes a n : Nat and a list and drops the first n elements from
-- the list
def drop : Nat → List α → List α
  | Nat.zero, xs => xs
  | _, [] => []
  | Nat.succ n, _ :: xs => drop n xs

#eval drop 2 [1, 2, 3, 4] 

-- This style of function definition can be used in conjunction with 
-- named parameters

def fromOption (default : α) : Option α → α
  | none => default
  | some x => x

#eval fromOption 4 (some 3)



-- Local Definitions

-- declaring variables midway through a calculation, see example below
-- with `unzip`

-- because we don't declare a variable we have to unzip xys twice
def unzip1 : List (α × β) → List α × List β
  | [] => ([], [])
  | (x, y) :: xys => 
    (x :: (unzip1 xys).fst, y :: (unzip1 xys).snd)

-- here we use `let` to declare local variable `unzipped`
def unzip2 : List (α × β) → List α × List β
  | [] => ([], [])
  | (x, y) :: xys => 
    let unzipped : List α × List β := unzip2 xys
    (x :: unzipped.fst, y :: unzipped.snd)

-- can go one step further and use pattern matching when one pattern
-- is enough to match all cases of a datatype. since the result of 
-- unzip3 is a pair of lists, and pairs have one constructor
-- we can replace `unzipped` with `(xs, ys)`
def unzip3 : List (α × β) → List α × List β
  | [] => ([], [])
  | (x, y) :: xys =>
    let (xs, ys) : List α × List β := unzip3 xys
    (x :: xs, y :: ys)

def zipped : List (Nat × String) := [(1, "Hello"), (2, "world!")]

#eval unzip1 zipped
#eval unzip2 zipped
#eval unzip3 zipped

-- biggest difference between let and def is that recursive
-- let definitions must be explicitly indicated with `let rec`

def reverse (xs : List α) : List α :=
  let rec helper : List α → List α → List α
    | [], soFar => soFar
    | y :: ys, soFar => helper ys (y :: soFar)
  helper xs []

#eval reverse [1, 2, 3]



-- Type Inference
-- Lean can often infer the type of an expression
-- for simplicity, we can leave out the explicit types
-- thus our unzip becomes
def unzip4 : List (α × β) → List α × List β
  | [] => ([], [])
  | (x, y) :: xys => 
    let (xs, ys) := unzip4 xys
    (x :: xs, y :: ys)

-- Natural Number Patterns
-- can use simpler syntax for interacting with natural numbers
-- similar to the way for lists
def halve (n : Nat) : Nat :=
    match n with
    | 0 => 0
    | 1 => 0
    | n + 2 => (halve n) + 1

#eval halve 4


-- Anonymous Functions

-- produce a function at expression level with `fun` syntax
-- essentially lambda functions
#check fun x => x + 1
#check fun (x : Int) => x + 1
#check fun {α : Type} (x : α) => x

#check fun
  | 0 => none
  | n + 1 => some n

-- Shorthand function definitions make things a bit easier
#check fun x => x + 1
#check (· + 1)

#eval ( fun x => 2 * x ) 5
#eval (· * 2) 5



-- Namespace
namespace NewNamespace
def triple (x : Nat) : Nat := 3 * x
def quadruple (x : Nat) : Nat := 4 * x
end NewNamespace

#check NewNamespace.triple
#check NewNamespace.quadruple

-- you can open namespaces
def timesTwelve (x : Nat) : Nat :=
  open NewNamespace in
  quadruple (triple x)
#eval timesTwelve 3

-- you can open the namespace prior to a command
-- use of name in the namespace must immediately follow
open NewNamespace in
#check quadruple 4
#check triple 32

-- to open the namespace for ALL subsequent commands, remove the `in`
open NewNamespace
#check quadruple 4
#check triple 32



-- if let
-- sometimes a function accepts a sum type, but doesn't
-- care about most of the constructors

-- example type definition
inductive Inline : Type where
  | lineBreak
  | string : String -> Inline
  | emph : Inline -> Inline
  | strong : Inline -> Inline

-- here a function that returns option string if the inline 
-- provided is made with string constructor
def Inline.string? (inline : Inline) : Option String :=
  match inline with
  | Inline.string s => some s
  | _ => none

-- can also be written using if let syntax
def Inline.ifletstring? (inline : Inline) : Option String :=
  if let Inline.string s := inline then
    some s
  else none



-- Positional Structure Arguments
structure Point where
  x : Float
  y : Float

-- recall this has two constructing syntaxes
#check Point.mk 1 2
#check ({ x := 1, y := 2} : Point)

-- Sometimes it is nicer to pass the arguments positionally
-- rather than by name
-- use \< and \> to make ⟨ ⟩ 
#check (⟨1, 2⟩ : Point)



-- String Interpolation
-- works very much like in python
#eval s!"three fives is {NewNamespace.triple 5}"

-- but not all expressions can be interpolated to strings
#eval s!"three fives is {NewNamespace.triple}"

