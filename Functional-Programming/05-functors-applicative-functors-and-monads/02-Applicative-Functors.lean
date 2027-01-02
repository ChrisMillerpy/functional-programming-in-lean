/- Applicative Functors

Applicative Functors are functors that have two additional
operations. `pure`, and `seq`

pure is the same as the Monad version
- pure [Applicative f] : α → f α

seq is similar to bind except the function
it accepts is itself wrapped in the datatype
- seq [Applicative f] : f (α → β) → (Unit → f α) → f β

See the Applicative instanve for Option
-/

#print Applicative

instance : Applicative Option where
  pure x := .some x -- α → f α
  seq f x :=        -- f (α → β) → (Unit → f α) → f β
    match f with
    | none => none
    | some g => g <$> x ()

#eval (Seq.seq (some (· + 1)) (fun () => some 2) : Option Nat)
-- >>> some 3

#eval (Seq.seq (none) (fun () => some 2) : Option Nat) 
-- >>> none

#eval (Seq.seq (some (· + 1)) (fun () => none) : Option Nat) 
-- >>> none

/- The purpose of the second argument being a function
from Unit → f α instead of just a value of type f α 
is so that seq can be more efficient.

Going down the none route in the Option instance
by providing none instead of some g will lead to 
a result drawing no influence from the input
Applicative value. Thus we don't need to waste time
evaluating what that value is.

See also the instance for Except ε
-/

instance : Applicative (Except ε) where
  pure x := .ok x
  seq f x :=
    match f with
    | .error e => .error e
    | .ok g => g <$> x ()

#eval (Seq.seq (.ok (· + 1)) (fun () => .ok 2) : Except String Nat)
-- >>> Except.ok 3

#eval (Seq.seq (.error "No function provided") (fun () => .ok 2) : Except String Nat)
-- >>> Except.error "No function provided"

#eval (Seq.seq (.ok (· + 1)) (fun () => .error "No value provided") : Except String Nat)
-- >>> Except.error "No value provided"


/- Like map <$> and bind >>= there is an infix operator
for seq that saves us the bother of invoking it directly

This also lets us not write the fun () bullshit as well.

<*> a b = seq a (fun () => b)
-/

#eval ((.ok (· + 1)) <*> (.ok 2) : Except String Nat)
-- >>> some 3

#eval ((.error "No function provided") <*> (.ok 3) : Except String Nat)
-- >>> Except.error "No function provided"

#eval ((.ok (· + 1)) <*> (.error "No value provided") : Except String Nat)
-- >>> Except.error "No value provided"


/- seq can be used for application of functions
that take multiple arguments in the instance
that those arguments are wrapped in an Applicative,
this is not the case Functor.map
-/

#check Add.add 3 -- >>> Add.add 3 : Nat → Nat

/- In a world where multiple argument functions are handled
with currying, providing one argument returns a function
expecting the next
-/

#check Add.add <$> (some 3)
/- >>> Add.add <$> some 3 : Option (Nat → Nat)

This exprerssion has type Option (Nat → Nat)
So our function has been returned inside the Option
how do we now apply the second argument, we can't
use map since that expects a function by itself
not one inside an Option. We use the seq
-/

#eval Add.add <$> (some 3) <*> (some 4) -- >>> some 7

/- Avoiding interspersing <$> with <*> 
we wrap the initial function in the Option as well
-/

#eval (some Add.add) <*> (some 3) <*> (some 4) -- >>> some 7


/- Not every Functor is an Applicative but every applicative
is a functor

Functor.map [Functor f] : (α → β) → (f α) → (f β)
Applicative.pure [Applicative f] : α → f α
Applicative.seq [Applicative f] : f (α → β) → (Unit → f α) → f β

Given an applicative we define Functor.map as follows:

Functor.map [Applicative f] (transformation : α → β) (start : f α) : f β :=
  Seq.seq (Pure.pure transformation) (fun () => start)
  or
  (.pure transformation) <*> start

in short notation

transformation <$> functor = (pure transformation) <*> functor
-/
