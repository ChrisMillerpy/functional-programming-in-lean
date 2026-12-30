/- Arithmetic in Monads

One might see that Monads are a complicated way to support side effects
in a language that doesn't have them, thus admitting a weakness of functional
programming. But actually it has benefits that warrant the syntactic cost.

1. Programs must be honest about the side effects they use in their types
2. Monads give the power to the user, since some languages don't have 
  particular sideeffects built in. In lean we can make anything possible.

So at the cost of the syntax complexity, lean is more powerful and more
transparent.

One example of a program making sense in variety of monads
is an evaluator for arithmetic expressions.
-/

inductive Expr (op : Type) where
  | const : Int → Expr op -- a number literal
  | prim : op → Expr op → Expr op → Expr op -- a primitive binary operator applied to two expr

-- inductive Arith where
--   | plus
--   | minus
--   | times
--   | div
--
--
-- open Expr in
-- open Arith in
-- -- 2 + 3
-- def twoPlusThree : Expr Arith := prim plus (const 2) (const 3)
--
-- open Expr in
-- open Arith in
-- -- 14 / (45 - 5 * 9)
-- def fourteenDivided : Expr Arith :=
--   prim div (const 14)
--     (prim minus (const 45)
--       (prim times (const 5) (const 9)))


/- Operations include division, div by zero is not allowed
thus evaluation of an expression might fail. We could represent
this with Option Int as the return type for evaluating the expression
-/
-- def applyPrim? : Arith → Int → Int → Option Int
--   | Arith.plus, x, y => pure (x + y)
--   | Arith.minus, x, y => pure (x - y)
--   | Arith.times, x, y => pure (x * y)
--   | Arith.div, x, y => if y == 0 then none else pure (x / y)
--
--
-- def evaluateOption : Expr Arith → Option Int
--   | Expr.const i => pure i
--   | Expr.prim p e1 e2 =>
--     evaluateOption e1 >>= fun v1 =>
--     evaluateOption e2 >>= fun v2 =>
--     applyPrim? p v1 v2
--
-- #eval evaluateOption twoPlusThree -- >>> some 5
-- #eval evaluateOption fourteenDivided -- >>> none

/- Because we handled the errors with >>= we just
need a small alteration to provide an error message
instead.
-/

-- def applyPrimE : Arith → Int → Int → Except String Int
--   | Arith.plus, x, y => pure (x + y)
--   | Arith.minus, x, y => pure (x - y)
--   | Arith.times, x, y => pure (x * y)
--   | Arith.div, x, y => if y == 0 then Except.error s!"Tried to divide {x} by zero!" else pure (x / y)
--
-- def evaluateExcept : Expr Arith → Except String Int
--   | Expr.const i => pure i
--   | Expr.prim p e1 e2 =>
--     evaluateExcept e1 >>= fun v1 =>
--     evaluateExcept e2 >>= fun v2 =>
--     applyPrimE p v1 v2
--
-- #eval evaluateExcept twoPlusThree
-- #eval evaluateExcept fourteenDivided

/- This still made us rewrite the evaluator once for each monad.
Instead, we can make the evaluator polymorphic over monads and
then the same evaluator can be used with either applyPrim function
to achieve the result.
-/

-- def evaluateM [Monad m] (applyPrim : Arith → Int → Int → m Int) : Expr Arith → m Int
--   | Expr.const i => pure i
--   | Expr.prim p e1 e2 => 
--     evaluateM applyPrim e1 >>= fun v1 =>
--     evaluateM applyPrim e2 >>= fun v2 =>
--       applyPrim p v1 v2

-- #eval evaluateM applyPrim? fourteenDivided
-- #eval evaluateM applyPrimE fourteenDivided

/- We can make a final refactor since our two
applyPrim functions largely have the same logic
except for the application of division, so we can
make that function polymorphic over monads as well.
So that we can specify just the application of division
in each side-effect case.
-/

inductive Prim (special : Type) where
  | plus
  | minus
  | times
  | other : special → Prim special

inductive CanFail where
  | div

def divOption : CanFail → Int → Int → Option Int
  | CanFail.div, x, y => if y == 0 then none else pure (x / y)

def divExcept : CanFail → Int → Int → Except String Int
  | CanFail.div, x, y => if y == 0 then Except.error s!"Tried to divide {x} by zero." else pure (x / y)

def applyPrim {special : Type} [Monad m] (applySpecial : special → Int → Int → m Int) :
    Prim special → Int → Int → m Int
  | Prim.plus, x, y => pure (x + y)
  | Prim.minus, x, y => pure (x - y)
  | Prim.times, x, y => pure (x * y)
  | Prim.other op, x, y => applySpecial op x y

def evaluateM {special : Type} [Monad m]
    (applySpecial : special → Int → Int → m Int) : 
    Expr (Prim special) → m Int
  | Expr.const i => pure i
  | Expr.prim p e1 e2 =>
    evaluateM applySpecial e1 >>= fun v1 =>
    evaluateM applySpecial e2 >>= fun v2 =>
    applyPrim applySpecial p v1 v2

-- 14 / (45 - 9 * 5)
def fourteenDivided := Expr.prim (Prim.other CanFail.div) (Expr.const 14) 
  (Expr.prim Prim.minus (Expr.const 45)
  (Expr.prim Prim.times (Expr.const 9) (Expr.const 5)))

#eval evaluateM divOption fourteenDivided
#eval evaluateM divExcept fourteenDivided


/- ### No Effects

Empty has no constructors, can be used in null situations.

Use `nomatch` with an expression with no constructors
to tell lean that the current expression need not return
because it could never have been called.

Here we are telling lean that there is not going to be any special operators
such as div, and thus we are able to follow just the easy ops that we know
use the pure route, and use Id monad which returns just the Int
-/

def applyEmpty [Monad m] (op : Empty) (_ : Int) (_ : Int) : m Int :=
  nomatch op

open Expr Prim in
#eval evaluateM (m := Id) applyEmpty (prim plus (const 5) (const (-14))) -- >>> -9


/- ### Nondeterministic Search

We can go a step further than handling failures when division by zero
occurs. We can use a sexy monad to 'nondeterministically search' for 
a set of answers that don't result in failure.

Example should make this clearer.

Add a function `choose` to the language of expressions that instructs
the evaluator to pick either of its args while searching
for non-failing results.

The result of the evaluator is now a multiset of values, rather than
a single value.

- n → {n} constants evaluate to the singleton set
- Arithmetic operators are other than division are called on each pair
  from the cartesian product of the operators.

  X + Y evaluates to { x + y | x ∈ X, y ∈ Y }
- Division X / Y evaluates to { x / y | x ∈ X, y ∈ Y, y ≠ 0 }
- A choice choose(x, y) evaluates to {x, y}


e.g.
- 1 + choose(2, 5) evaluates to {3, 6}
- 1 + 2/0 evaluates to {}
- 90 / (choose(-5, 5) + 5) evaluates to {9}

The monad to represent this non-deterministic effect should be able
to represent none, one, and many answers. It ends up looking similar to a list.
But instead of storing the rest of the answers plainly, we store a function that
can compute them on demand.
-/

inductive Many (α : Type) where
  | none : Many α
  | more : α → (Unit → Many α) → Many α

/- Pretty janky toString instance just for usability
   ======
-/
def Many.toString [ToString α] : Many α → Bool → String
  | Many.none, _ => "Many.none"
  | Many.more x xs, addBrackets => s!"{x}, {if addBrackets then "(" else ""}{Many.toString (xs ()) false}{if addBrackets then ")" else ""}"

instance [ToString α] : ToString (Many α) where
  toString x := Many.toString x true
/- ====== -/

/- Storing one value uses Many.more but the function that returns
the rest of the values returns Many.none since we encode a singleton.
-/
def Many.one (x : α) : Many α := Many.more x (fun () => Many.none)

def Many.union : Many α → Many α → Many α
  | Many.none, ys => ys
  | Many.more x xs, ys => Many.more x (fun () => union (xs ()) ys)

/- In the above `(xs ())` evaluates the function to the Many α object
containing the remaining values in the multiset.
So `(xs ()) : Many α` and we are taking the union of that and `ys : Many α`
so this is nothing but a cheeky recursive function exactly analagous
to combining two lists.
-/

-- def A := Many.more (1 : Int) (fun () => Many.one 2)
-- def B := Many.more (3 : Int) (fun () => Many.one 4)
--
-- #eval A.union B -- >>> 1, (2, 3, 4, )

/- Convenience constructor from a list.
Again, just a cheeky recursion.
-/
def Many.fromList : List α → Many α
  | [] => Many.none
  | x :: xs => Many.more x (fun () => fromList xs)

def A := Many.fromList [1, 2]
def B := Many.fromList [3, 4]
#eval A.union B -- >>> 1, (2, 3, 4, )


/- take up to the first (_ : Nat) elements from the many
-/
def Many.take : Nat → Many α → List α
  | 0, _ => []
  | _ + 1, Many.none => []
  | n + 1, Many.more x xs => x :: (xs ()).take n

/- Take all elements from the many
-/
def Many.takeAll : Many α → List α
  | Many.none => []
  | Many.more x xs => x :: (xs ()).takeAll


/- We now need to make a bind operator for our Many Monad

recall bind : m α → (α → m β) → m β
so bind takes a lastMany and a function for what to 
do next and returns the bound result
-/

def Many.bind : Many α → (α → Many β) → Many β
  | Many.none, _ => Many.none
    /- Just like the failure route for Option.none -/
  | Many.more x xs, f =>
    (f x).union (bind (xs ()) f)
    /- Here we map all of the possibilities in the multiset with f
    and return the union of all of these. Like a listified
    version of the Option.some x => f x : Option β route
    in the bind operator for Option
    -/

/- Many.one is our Monad.pure and Many.bind is Monad.bind

See that they obey the Monad contract
1) Left Identity
  `bind (pure v) f` ?= `f v`
  we have pure v = Many.one v
  so `f v : Many β`
2) Right Identity
  `bind v pure` ?= `v`
  if v is pure x
  then by above have `bind (pure x) pure` = `pure x`
  else v is Many.none or Many.more x xs with xs non-trivial.
    Many.none, get Many.none
    Many.more x xs get (pure x).union (bind (xs ()) pure)
      this resolves to Many.more x xs
3) i can't be bothered tbh
-/

instance : Monad Many where
  pure := Many.one
  bind := Many.bind

/- Now an example to see what all the fuss is about.
-/

def addsTo (goal : Nat) : List Nat → Many (List Nat)
  | [] => -- Taking an empty list
    if goal == 0 then
      pure [] -- if we are aiming for zero, return Many.one [] = {[]} singleton multiset of lists with empty list as only element
    else
      Many.none -- if we are aiming to add to more than zero, then our multiset is {} = ∅
  | x :: xs => -- if we are taking a non-empty list of input Nats
    if x > goal then -- if our first element is bigger than the goal then no list containing this
                     -- element will add to the goal. so we just throw it away and keep searching
                     -- the tail of the list
      addsTo goal xs -- return the result of addsTo goal xs for the rest of the list
    else -- so x <= goal, we are either still under the goal or at it.
         -- thus our element x could be part of a successful sum to the goal.
         -- so we use the bind infix operator to do something????
      (addsTo goal xs).union -- check to see if any subsets of the tail add to the goal
                             -- the answers for this will not contain our element x 
                             -- since they are the other combinations excluding x that
                             -- still add to our goal.
        (addsTo (goal - x) xs >>= fun answer => -- see if any combination of the elements
          pure (x :: answer))                   -- of the tail add to (goal - x), i.e. would
                                                -- be part of a sum including x to goal
                                                -- here we either get a Many.none if nothing
                                                -- in the tail could be used to add to the goal - x
                                                -- in which case the none path of bind spits out none
                                                -- and we know there are no combinations of elements
                                                -- including x that would sum to goal
                                                -- Or we hit a Many.more result of subsets of the tail
                                                -- which add to goal - x. Then adding x to each of these will
                                                -- result in an answer that adds to goal.


/- Wow, recursion can be very complimple (complicated and simple at the same time)
-/

#eval (addsTo 5 [1]) -- >>> Many.none
#eval addsTo 5 [5] -- >>> Many.one [5]
#eval addsTo 5 [5, 10, 3, 2] -- >>> [3, 2], ([5], Many.none)
#eval addsTo 5 [1, 4, 5, 3, 11, 2] -- >>> [3, 2], ([5], [1, 4], Many.none)


/- Just a little helper to show the result a bit nicer -/
def printList [ToString α] : List α → IO Unit
  | [] => pure ()
  | x :: xs => do -- do notation... lil teaser
    IO.println x
    printList xs

#eval printList (addsTo 15 [1, 2, 3, 4, 5, 6, 7 ,8 ,9, 10]).takeAll
/- >>>
[7, 8]
[6, 9]
[5, 10]
[4, 5, 6]
[3, 5, 7]
[3, 4, 8]
[2, 6, 7]
[2, 5, 8]
[2, 4, 9]
[2, 3, 10]
[2, 3, 4, 6]
[1, 6, 8]
[1, 5, 9]
[1, 4, 10]
[1, 3, 5, 6]
[1, 3, 4, 7]
[1, 2, 5, 7]
[1, 2, 4, 8]
[1, 2, 3, 9]
[1, 2, 3, 4, 5]
-/


/- Back to the world of arithmetic operator using Multisets
The choose operator can be used to nondeterministically select a value,
with division by zero rendering prior selections invalid.

To be honest I am not quite sure what this is going to do
Example will clarify
-/

/- Type to represent the occasions where we need to use a search -/
inductive NeedsSearch where
  | div -- We use the search when dividing to work around division by zero
  | choose -- We use the search when choosing (what is choosing for?)

def applySearch : NeedsSearch → Int → Int → Many Int
  | NeedsSearch.choose, x, y =>
    Many.fromList [x, y]
  | NeedsSearch.div, x, y =>
    if y == 0 then
      Many.none
    else Many.one (x / y)

open Expr Prim NeedsSearch

-- 1 + choose(2, 5)
#eval (evaluateM applySearch
        (prim plus (const 1)
          (prim (other choose) (const 2)
            (const 5)))).takeAll
-- >>> [3, 6]

-- 1 + (2 / 0)
#eval (evaluateM applySearch
        (prim plus (const 1)
          (prim (other div) (const 2)
            (const 0)))).takeAll
-- >>> []

-- 90 / (choose(-5, 5) + 5)
#eval (evaluateM applySearch
        (prim (other div) (const 90)
          (prim plus (prim (other choose) (const (-5)) (const 5))
            (const 5)))).takeAll
-- >>> [9]


/- ### Custom Environments

Evaluator can be made user extensible by letting strings be used as operators
and providing mappings from strings to functions. Mapping function names to 
implementations is called an environment.

The env needs to be passed in each recursive call. We can cleanly
add this functionality with a monad instance instead of an environment
argument. 

At a first guess, this might be something that makes use of State-like
behaviour.

Using functions as a monad is typically called a reader monad.
- Constants n evaluate to constant functions λe.n
- Arithmetic operations evaluate to functions that pass
  their args on, so f + g → λe.f(e) + g(e)
- Custom operators evaluate to the result of applying
  the custom operation to the arguments. So `f OP g`
  → λe.{h(f(e), g(e)) if e contains (OP, h); 0 otherwise}
-/


/- Define the Reader type and the effect that allows the user
to get ahold of the environment.
-/

/- So the Reader Type is the type of a function from ρ → α -/
def Reader (ρ : Type) (α : Type) : Type := ρ → α

/- read is a Reader, the identity function -/
def read : Reader ρ ρ := fun env => env

/- It is convention to use ρ for the Type of environments -/

/- pure operation is a generator of constant function -/
def Reader.pure (x : α) : Reader ρ α := (fun _ => x)

/- Bind is trickier. Its type should be
Reader ρ α → (α → Reader ρ β) → Reader ρ β
unfold def of Reader ρ α

(ρ → α) → (α → ρ → β) → (ρ → β)

So bind should take an environment reading function
and a function from the result of the environment reading 
function to another environment reading function, mapping
this to an environment reading function.
-/

def Reader.bind (result : Reader ρ α) (next : α → Reader ρ β) : Reader ρ β :=
  fun env => next (result env) env

/- Can spend some effort proving that this satisfies the monad contract.
Bit boring, so skipping

We then can define our Monad instance
-/

instance : Monad (Reader ρ) where
  pure x := fun _ => x
  bind x f := fun env => f (x env) env

-- Env is a list of function names paired with their implementations on integers
abbrev Env : Type := List (String × (Int → Int → Int))

def exampleEnv : Env := [("max", max), ("mod", (· % ·))]

#check List.lookup
-- >>> List.lookup.{u, v} {α : Type u} {β : Type v} [BEq α] : α → List (α × β) → Option β
-- takes a key and a list of pairs and returns the value in an Option if it exists
-- We can use this for the applyPrimReader

/- Take the operation string and the two integers as input, return a Reader that 
waits for the environment and then returns an integer.

This Reader reads the environment and then looks up the operation
in the env, if it is there, we execute the operation,
if it is not there we return pure 0, the constant zero function
-/
def applyPrimReader (op : String) (x : Int) (y : Int) : Reader Env Int :=
  read >>= fun env =>
  match env.lookup op with
  | none => pure 0
  | some f => pure (f x y)

open Expr Prim in
-- max(5 + 4, 3 * 2)
#eval evaluateM applyPrimReader
        (prim (other "max") (prim plus (const 5) (const 4))
          (prim times (const 3)
          (const 2)))
        exampleEnv
-- >>> 9
