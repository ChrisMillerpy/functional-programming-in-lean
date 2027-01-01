/- Functors, Applicative Functors, and Monads

Functors and Monads describe operations for types that
are still waiting for a type argument. Functors describe
containers in which the data can be transformed, and Monads
describe an encoding of programs with side effects.


## Functors

Recall that a functor is anything that has
an override for map. So List is a functor.

The list requires a type to be complete: 
It must be List Float, or List Nat, ...

and map defines how to take a function (α → β)
and a functor specified by α and turns it into 
a functor specified by β

hence we see:
Functor : Type → Type
Functor.map : {α β : Type} (α → β) → f α → f β

e.g. -/
#eval Functor.map (fun n => - n.toInt8) ([1, 2, 3] : List Nat)
-- >>> [-1, -2, -3]


/-
## Monads

For monads I'd be lying if I said they aren't still
a bit hard to get my head around. But I can at least
remember their type signatures and drag myself through
their use with those.

Monad : Type → Type
Monad.pure : α → m α
Monad.bind : m α → (α → m β) → m β

e.g. -/

#eval (Monad.toApplicative.pure 1 : Option Nat)
-- >>> some 1

#eval (Monad.toBind.bind (some 1) (fun n => some (n + 1)))
-- >>> some 2

/- I presume we will learn why we need to go via
these toApplicative and toBind fields in this chapter xD
-/

/- The understanding of Monad and Functor above is incomplete.
Option has instances for both, simultaneously representing
an optional value and a computation that might fail to return
a value.

- From data-structure perspective, Option is a like a nullable
type, like a list that can contain at most 1 value.

From control-structure perspective, Option represents a program
that might terminate early without result.

Programs that use the functor instance treat it data structurally.
Programs that use the monad instance treat it control structurally.


When you get to the core of it, every monad is a functor. It seems 
reasonable enough given that bind is sort of a way of getting at 
the object inside with any chosen function just like map.

There is an intermediate abstraction called an Applicative Functor
which sits between the two, useful enough, yet not a full Monad.

Functor << Applicative Functor << Monad
-/

#print Applicative
/- >>>
class Applicative.{u, v} (f : Type u → Type v) : Type (max (u + 1) v)
number of parameters: 1
parents:
  Applicative.toFunctor : Functor f
  Applicative.toPure : Pure f
  Applicative.toSeq : Seq f
  Applicative.toSeqLeft : SeqLeft f
  Applicative.toSeqRight : SeqRight f
fields:
  Functor.map : {α β : Type u} → (α → β) → f α → f β :=
    fun {α β} x y ↦ pure x <*> y
  Functor.mapConst : {α β : Type u} → α → f β → f α :=
    fun {α β} ↦ Functor.map ∘ Function.const β
  Pure.pure : {α : Type u} → α → f α
  Seq.seq : {α β : Type u} → f (α → β) → (Unit → f α) → f β
  SeqLeft.seqLeft : {α β : Type u} → f α → (Unit → f β) → f α :=
    fun {α β} a b ↦ Function.const β <$> a <*> b ()
  SeqRight.seqRight : {α β : Type u} → f α → (Unit → f β) → f β :=
    fun {α β} a b ↦ Function.const α id <$> a <*> b ()
constructor:
  Applicative.mk.{u, v} {f : Type u → Type v} [toFunctor : Functor f] [toPure : Pure f] [toSeq : Seq f]
    [toSeqLeft : SeqLeft f] [toSeqRight : SeqRight f] : Applicative f
field notation resolution order:
  Applicative, Functor, Pure, Seq, SeqLeft, SeqRight
<<< -/


/- Remember there is also some special syntax for to
access Functor.map and Monad.bind

infix operators:
- a <$> b = Functor.map a b
- a >>= b = Monad.toApplicative.bind a b
-/

#eval Functor.map (fun n => - n.toInt8) ([1, 2, 3] : List Nat) -- >>> [-1, -2, -3]
#eval (fun n => - n.toInt8) <$> ([1, 2, 3] : List Nat) -- >>> [-1, -2, -3]

#eval (Monad.toBind.bind (some 1) (fun n => some (n + 1))) -- >>> some 2
#eval (some 1) >>= (fun n => some (n + 1)) -- >>> some 2
