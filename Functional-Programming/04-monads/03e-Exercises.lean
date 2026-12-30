/- Exercises

1. Check the monad contract for State σ and Except ε

Tbh, First step is understanding what the fuck state is.
-/

def State (σ : Type) (α : Type) : Type := σ → (σ × α)

def State.pure {σ : Type} {α : Type} (x : α) : σ → (σ × α) :=
  fun s => (s, x)

def State.bind {σ : Type} {α : Type} {β : Type}
    (startState : State σ α)
    (next : α → State σ β) : State σ β :=
  fun s => 
    let (s', x) := startState s
    next x s'

def get : State σ σ :=
  fun s => (s, s)

def set (s : σ) : State σ Unit :=
  fun _ => (s, ())

instance : Monad (State σ) where
  pure := State.pure -- α → State σ α
  bind := State.bind -- State σ α → (α → State σ β) → State σ β

def increment (howMuch : Int) : State Int Int :=
  get >>= fun i =>
  set (i + howMuch) >>= fun () =>
  pure i

/- increment without the infix 

def increment (howMuch : Int) : State Int Int :=
  bind get (fun i =>
    bind set (i + howMuch) (fun () =>
      pure i))
-/

#check increment 5  -- >>> increment 5 : State Int Int
--                         increment 5 : Int → (Int, Int)
#eval increment 5 1 -- >>> (6, 1) = (final state, value)

/- So this is a bit of a contrived example tbh, the value
serves very little use in the state.
-/

/- Let's go through the monad contract
recall: pure v = (fun s => (s, v))

pure v : σ → (σ × α)
next : α → σ → (σ × β)

bind (pure v) next
→ bind (fun s => (s, v)) next
→ fun s =>
    let (s', v) = (pure v) s # We know that s' = s in this case
    next v s'
→ fun s => next v s = next v

bind v pure
→ bind v (fun x => fun s => (s, x))
→ fun s =>
  let (s', x) := v s
  (fun x' => fun s'' => (s'', x')) | (s'' = s', x' = x)
→ fun s =>
  let (s', x) := v s
  (s', x)
-/

/- Bruh this shit is booky tbh. I'm too ill for it
I'm going to move on to do notation
-/
