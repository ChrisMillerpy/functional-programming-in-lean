/- Exercises

1. Define a function BinTree.mapM by analogy to mapM. This function
should apply a monadic function to each data entry in a tree, as a preorder
traversal. The type signature should be

def BinTree.mapM [Monad m] (f : α → m β) : BinTree α → m (BinTree β)
-/

inductive BinTree (α : Type) where
  | leaf : BinTree α
  | branch : BinTree α → α → BinTree α → BinTree α
  deriving Repr

def tree : BinTree Nat := .branch .leaf 1 (.branch .leaf 2 .leaf)

def BinTree.mapM [Monad m] (f : α → m β) : BinTree α → m (BinTree β)
  | .leaf => pure .leaf
  | .branch l x r =>
    f x >>= fun val =>
    l.mapM f >>= fun left =>
    r.mapM f >>= fun right =>
      pure (.branch left val right)

/- So to test this I want to double while logging.
-/

structure WithLog (logged : Type) (α : Type) where
  log : List logged
  val : α

instance {logged : Type} : Monad (WithLog logged) where
  pure x := {log := [], val := x}
  bind result next :=
    let {log := thisLog, val := thisVal} := result
    let {log := nextLog, val := nextVal} := next thisVal
    {log := thisLog ++ nextLog, val := nextVal}

def doubleAndLog (n : Nat) : WithLog String Nat :=
  {log := [s!"Doubled {n}"], val := 2 * n}

#eval tree.mapM doubleAndLog
/- >>>
{ log := ["Doubled 1", "Doubled 2"],
  val := BinTree.branch (BinTree.leaf) 2 (BinTree.branch (BinTree.leaf) 4 (BinTree.leaf)) }
-/


/- 2. First, write a convincing argument that the Monad instance for 
Option satisfies the monad contract. Then, consider the following instance:

instance : Monad Option where
  pure x := some x
  bind opt next := none

Both methods have the correct type. Why does this instance violate
the monad contract?

i. Ok, so the instance for Monad Option is

instance : Monad Option where
  pure x := some x
  bind opt next :=
    match opt with
    | none => none
    | some y => next y

consider left identity requirement.
`bind (pure v) f`
We match on pure v, since it is pure, it is some v
thus we do next v, and next is f, so this is: `f v`

consider the right identity requirement.
`bind v pure`
we match on v,

if v is none then
  we return none
  thus `bind v pure` = `none` = `v`
else
  v is `some x` and we return 
  `pure x`, pure = some, so 
  `bind v pure` = `some x` = `v`

consider the associativity property

`bind (bind v f) g`

if v is none
  then result of bind v f is none
  and result of bind (bind v f) g is none
  == NONE ==
else v is some x
  the result of bind v f is f x
  if f x is none
    the result of bind (f x) g is none
    == NONE ==
  else f x is some y
    the result of bind (some y) g is g y
    == g y ==

`bind v (fun z => bind (f z) g)`

if v is none
  then the result of bind v (...)
  is none
  == NONE ==
else v is some x
  so the result of bind v (...) is
  bind (f x) g
  if f x is none
    then result is none
    == NONE ==
  else f x is some y
    the result is g y
    == g y ==

so the two expressions are equivalent


ii. Now why does the instance of Monad Option
fail the contract?

Consider

bind (pure v) f

bind always returns none

this is not equal to (pure v)
since pure = some

so we fail the left identity expression.
-/

