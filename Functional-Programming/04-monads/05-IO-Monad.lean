/- The IO Monad 

More discussion on the two perspectives of an IO action.
The external "instructions to runtime system" and the internal
world token transformation. I'm going to just keep thinking
of them as possibly failible code that returns either
the result or an error. And understand now that IO is a monad.


We delve into the underlying structure of IO by using #print
This reveals internals of lean datatypes and definitions.
-/

#print Nat /- >>>
inductive Nat : Type  -- An inductive type
number of parameters: 0   -- Not polymorphic
constructors:  -- two constructors
Nat.zero : Nat -- first constructor is a const
Nat.succ : Nat → Nat -- second is a function
-/


#print String.toLower /- >>>
def String.toLower : String → String :=   -- A function string to string
fun s ↦ String.map Char.toLower s   -- implementation uses map to iterate over the string applying
                                    -- Char.toLower to each character
-/


#print List.head? /- >>>
def List.head?.{u} : {α : Type u} → List α → Option α :=   -- the .{u} syntax can be ignored, haven't got to it yet
fun {α} x ↦ match on constructor and return none or some a
  match x with
  | [] => none
  | a :: tail => some a
-/


#print IO /- >>>
@[reducible] def IO : Type → Type :=
EIO IO.Error
<<<

So IO is defined in terms of other structures EIO and IO.Error
[@reducible] I think just means the definition can be unfolded. Similar to abbrev.
Claude says that abbrev is `@[reducible, inline] def` so this is slightly "less bespoke"
than abbrev, but FAIAP it is the same.
-/


#print IO.Error /- >>>
inductive IO.Error : Type  -- an inductive type
number of parameters: 0 -- non polymorphic
constructors:  -- 19 constructors
IO.Error.alreadyExists : Option String → UInt32 → String → IO.Error
IO.Error.otherError : UInt32 → String → IO.Error
IO.Error.resourceBusy : UInt32 → String → IO.Error
IO.Error.resourceVanished : UInt32 → String → IO.Error
IO.Error.unsupportedOperation : UInt32 → String → IO.Error
IO.Error.hardwareFault : UInt32 → String → IO.Error
IO.Error.unsatisfiedConstraints : UInt32 → String → IO.Error
IO.Error.illegalOperation : UInt32 → String → IO.Error
IO.Error.protocolError : UInt32 → String → IO.Error
IO.Error.timeExpired : UInt32 → String → IO.Error
IO.Error.interrupted : String → UInt32 → String → IO.Error
IO.Error.noFileOrDirectory : String → UInt32 → String → IO.Error
IO.Error.invalidArgument : Option String → UInt32 → String → IO.Error
IO.Error.permissionDenied : Option String → UInt32 → String → IO.Error
IO.Error.resourceExhausted : Option String → UInt32 → String → IO.Error
IO.Error.inappropriateType : Option String → UInt32 → String → IO.Error
IO.Error.noSuchThing : Option String → UInt32 → String → IO.Error
IO.Error.unexpectedEof : IO.Error
IO.Error.userError : String → IO.Error
<<<

Represents all possible errors that could occur from an IO action.
-/


#print EIO /- >>>
def EIO : Type → Type → Type :=
fun ε α ↦ EST ε IO.RealWorld α
<<<

A function of two types to a type. defined in terms of EST and
IO.RealWorld

EIO ε α is an IO action that either terminates with error of type ε or 
succeeds with value of type α. So IO α = EIO IO.Error α is a polymorphic type
that is either going to terminate with an error of type IO.Error or succeed
with a value of type α.

So this is very similar to our Except ε α monad from before.
-/


#print EST /- >>>
def EST : Type → Type → Type → Type :=
fun ε σ α ↦ ST.Internal.Void σ → EST.Out ε σ α
<<<

A function of three types to a type. defined in terms of ST.Internal.Void
and EST.Out

This is getting a bit deep now but here we go. A program of type EST ε σ α 
is a function that accepts a type of error ε, a type of state σ, and a 
type of output α.

So this is like (State σ α ⊕ Except ε α) in some sense.

ST.Internal.Void σ is a primitive wrapper around the state. 
Quickly diving down into this
-/


#print ST.Internal.Void /- >>>
def ST.Internal.Void : Type → Type :=
fun σ ↦ (ST.Internal.Void.nonemptyType σ).type
<<<

A program of type ST.Internal.Void accepts one state type σ
and returns a new type via the below.
-/
#print ST.Internal.Void.nonemptyType /- >>>
opaque ST.Internal.Void.nonemptyType : Type → NonemptyType
<<<

An opaque constant is one that is not subject to "δ-reductions" 
in the kernel. I think this essentially means the kernel stops
unfolding if it hits this.
-/
#print NonemptyType /- >>>
def NonemptyType.{u} : Type (max 0 (u + 1)) :=
{ α // Nonempty α }
<<<
-/
#print Nonempty /- >>>
inductive Nonempty.{u} : Sort u → Prop
number of parameters: 1
constructors:
Nonempty.intro : ∀ {α : Sort u} (val : α), Nonempty α
<<<

Given a type α it returns a proof that there exists evidence
of the type.
-/


/- Lets get back on track. Look at EST.Out -/
#print EST.Out /- >>>
inductive EST.Out : Type → Type → Type → Type
number of parameters: 3
constructors:
EST.Out.ok : {ε σ α : Type} → α → ST.Internal.Void σ → EST.Out ε σ α
EST.Out.error : {ε σ α : Type} → ε → ST.Internal.Void σ → EST.Out ε σ α
<<<

Very similar to Except ε α
Looking into the monad instance for EST.Out we will
need pure and bind instances.
-/
#print EST.pure /- >>>
protected def EST.pure : {α ε σ : Type} → α → EST ε σ α :=
fun {α ε σ} a s ↦ EST.Out.ok a s
<<<

protected just means that if you open the EST namespace, you 
still have to reference this function explicitly as EST.pure
to prevent clashes with other pure functions.

See that this is the same as Except.ok
-/
#print EST.bind /- >>>
protected def EST.bind : {ε σ α β : Type} → EST ε σ α → (α → EST ε σ β) → EST ε σ β :=
fun {ε σ α β} x f s ↦
  match x s with
  | EST.Out.ok a s => f a s
  | EST.Out.error e s => EST.Out.error e s
<<<

Again similar to Except, check the input monad variable. If it is ok, proceed
with the function applied, if it is an error, forward the error on.
-/


/- The long and short of this is that IO is a Monad which tracks state and
errors simultaneously. Collection of available errors are seen in IO.Errors
datatype. The state is a type that represents the real world.
-/
