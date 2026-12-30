/- The Monad Type Class

The last exercise showed that the pattern of
having a Monad is desirable. So now we go over
the type class for monads

Below is approximately the def of the Monad type
class.
-/

class Monad (m : Type → Type) where
  pure : α → m α
  bind : m α → (α → m β) → m β

/- The Monad instance for Option and Except
are here
-/

instance : Monad Option where
  pure x := some x
  bind x next :=
    match opt with
    | none => none
    | some x => next x

instance : Monad (Except ε) where
  pure x := Except.ok x
  bind attempt next :=
    match attempt with
    | Except.error e => Except.error e
    | Except.ok x => next x

/- Monad.bind is infix mapped to >>=
thus you can use the bind function with that 
infix operator.

Here we see an example of use
-/

def FTFSth [Monad m] (lookup : List α → Nat → m α) (xs : List α) : m (α × α × α × α) :=
  lookup xs 0 >>= fun first =>
  lookup xs 2 >>= fun third =>
  lookup xs 4 >>= fun fifth =>
  lookup xs 6 >>= fun seventh =>
    pure (first, third, fifth, seventh)

def slowMammals : List String := ["Three-toed sloth", "Slow loris"]

#eval FTFSth (fun xs i => xs[i]?) slowMammals


