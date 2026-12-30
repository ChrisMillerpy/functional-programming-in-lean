/- One API, Many Applications

We define lots of behaviour via instances of the Monad API.

Lean has dedicated syntax to make this API easy to use.
-/

/- ### Checking for none: DRY-/

-- this isn't too bad
def first (xs : List α) : Option α :=
  xs[0]?

-- this is worse
def firstThird (xs : List α) : Option (α × α) :=
  match xs[0]? with
  | none => none
  | some first =>
    match xs[2]? with
    | none => none
    | some third =>
      some (first, third)

/- you can imaging that firstThirdFifth would be horrible
that is because this code is addressing two concerns simultaneously.
First : extracting numbers
Second : checking all are non-null

Often we can lift repetitive segments to a helper function
-/

-- def andThen (opt : Option α) (next : α → Option β) : Option β :=
--   match opt with
--   | none => none
--   | some x => next x

-- now we can make firstThirdFifth a bit easier

-- def firstThirdFifth (xs : List α) : Option (α × α × α) :=
--   andThen xs[0]? (fun first =>
--     andThen xs[2]? (fun third =>
--       andThen xs[4]? (fun fifth =>
--         some (first, third, fifth))))

/- This is nicer than the alternative, but still a little
fucked tbh. We thus motivate a nicer syntax for this

### Infix Operators

We can declare infix operators using infix, infixl, and infixr
commands, which create resp. non-assoc, left-assoc, right-assoc 
operators.

When chained, left associative stacks brackets on the left
addition is left associative
so x + y + z → ((x + y) + z)
exponentiation is right associative
so x ^ y ^ z → (x ^ (y ^ z))
comparison is non-associative so chaining is not permitted
x < y < z is not allowed, requires manual parentheses every time


We can make an infix operator to make andThen clearer
The number after the colon represents the precedence of 
the operator. Essentially used for order of operations

+ has precedence 65, * has 70

Higher precedence means it occurs first

so  x + y * z → x + (y * z)
and x + y * z ↛ (x + y) * z
-/

-- infixl:55 " ~~> " => andThen

/- so our function becomes even clearer
by using ~~>
-/

-- example (xs : List α) : Option (α × α × α) :=
--   xs[0]? ~~> fun first =>
--   xs[2]? ~~> fun third =>
--   xs[4]? ~~> fun fifth =>
--     some (first, third, fifth)

/- ### Propogating Error Messages

There is no built-in exception mechanism
in functional programming, because throwing or
catching exceptions is not compatible with the
step by step evaluation model for expressions.

We accomplish this by defining a datatype
that is either a error or a result
-/

-- inductive Except (ε : Type) (α : Type) where
--   | error : ε → Except ε α
--   | ok : α → Except ε α
-- deriving BEq, Hashable, Repr
--
-- /- ε is the Type that the errors take and
-- α is the type that the ok takes
--
-- Similar to option but the equivalent of none
-- gets to carry some information
--
-- Use Except to indicate faliure to find an entry in a
-- list.
-- -/
--
-- def get (xs : List α) (i : Nat) : Except String α :=
--   match xs[i]? with
--   | none => Except.error s!"Index {i} not found (maximum is {xs.length - 1})"
--   | some x => Except.ok x
--
-- #eval get [1, 2, 3] 0 -- >>> Except.ok 1
-- #eval get [1, 2, 3] 5 -- >>> Except.error "Index 5 not found (maximum is 2)"
--
-- /- We use this instead of Option inside our andThen
-- function so that we can return more information.
-- -/
--
-- def andThen (attempt : Except ε α) (next : α → Except ε β) : Except ε β :=
--   match attempt with
--   | error e => Except.error e
--   | ok x => next x
--
-- /- we can shorten the syntax by making two helper
-- function similar to how none and some can be used
-- with an Option
-- -/
--
-- def ok (x : α) : Except ε α := Except.ok x
-- def fail (e : ε) : Except ε α := Except.error e
--
-- /- thus we can tidy up our get to be clearer
-- -/
--
-- def get (xs : List α) (i : Nat) : Except String α :=
--   match xs[i]? with
--   | none => fail s!"Index {i} not found (maximum is {xs.length - 1})"
--   | some x => ok x
--
-- infixl:55 " ~~> " => andThen
--
-- example (xs : List α) : Except String (α × α × α) :=
--   get xs 0 ~~> fun first =>
--   get xs 2 ~~> fun third =>
--   get xs 4 ~~> fun fifth =>
--     ok (first, third, fifth)


/- ### Logging
We do something similar for logging
we define a structure for the result
for the sake of clarity instead of using a pair
-/

structure WithLog (logged : Type) (α : Type) where
  log : List logged
  val : α

def andThen (result : WithLog α β) (next : β → WithLog α γ) : WithLog α γ :=
  let {log := thisOut, val := thisRes} := result
  let {log := nextOut, val := nextRes} := next thisRes
  {log := thisOut ++ nextOut, val := nextRes}

/- We change the meaning of ok and make another
helper function save to use in place of the fail 
from error or none in option.
-/

def ok (x : β) : WithLog α β := {log := [], val := x}
def save (data : α) : WithLog α Unit :=
  {log := [data], val := ()}

def isEven (i : Int) : Bool :=
  i % 2 == 0

def sumAndFindEvens : List Int → WithLog Int Int
  | [] => ok 0
  | i :: is =>
    andThen (if isEven i then save i else ok ()) fun () =>
    andThen (sumAndFindEvens is) fun sum =>
    ok (i + sum)

#eval sumAndFindEvens [1, 2, 3, 4, 5] -- >>> { log := [2, 4], val := 15 }

/- These examples all follow a pattern

- A polymorphic type such as Option, Except ε, WithLog α
- An operator andThen takes care of a repetitive
  aspect of sequencing programs that have this type
- An operator ok that is used for the success path
- Some operators none, fail, save that are used for the fail
path
- Some operators none, fail, save that are used for the fail
  path to use the Polymorphic Type as intended.

This style of API is called a monad. The idea is that each monad
encodes a particular kind of side effect using tools provided by
Lean.
-/
