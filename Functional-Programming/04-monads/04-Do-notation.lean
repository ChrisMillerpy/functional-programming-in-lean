/- Do-notation

The infix operator >>= is still quite noisy. To get around this 
we introduce the do notation to stop having to define functions

The same do notation as used for IO, we now know that IO is a monad.

the first translation of do is when the only statement in the do is 
a single expression E. In this case the do is removed

do E
translates to
E
-/

def f1 (x y : Nat): Option Nat := do
  x + y

#eval f1 2 3 -- >>> some 5

/- Second translation is when first statement of the do 
is a let with ← left arrow binding a local variable.
This translates to use of >>= with a function that 
binds that very same variable

do let x ← E1
  Stmt
  ...
  E2

translates to

E1 >>= fun x =>
  do Stmt
     ...
     E2
-/

/- Third translation is for first statement being an expression
In which case it is considered a monadic action returning Unit

do E1
   Stmt
   ...
   E2

translates to

E1 >>= fun () =>
  Stmt
  ...
  E2
-/

/- Fourth translation for when first statement is a let using :=
this is translated as an ordinary let expression.

do let x := E1
   Stmt
   ...
   E2

translates to

let x := E1
do Stmt
   ...
   E2
-/


/- Let's recreate several of the examples with do notation 

The lookup example
-/

-- Using the infix notation
example [Monad m] (lookup : List α → Nat → m α) (xs : List α) : m (α × α × α × α) :=
  lookup xs 0 >>= fun first =>
  lookup xs 2 >>= fun third =>
  lookup xs 4 >>= fun fifth =>
  lookup xs 6 >>= fun seventh =>
  pure (first, third, fifth, seventh)

-- Using do notation
example [Monad m] (lookup : List α → Nat → m α) (xs : List α) : m (α × α × α × α) := do
  let first ← lookup xs 0
  let third ← lookup xs 2
  let fifth ← lookup xs 4
  let seventh ← lookup xs 6
  pure (first, third, fifth, seventh)

/- The BinTree example -/

def State (σ : Type) (α : Type) : Type := σ → (σ × α)

def State.pure (x : α) : State σ α :=
  fun s => (s, x)

def State.bind (initialState : State σ α) (next : α → State σ β) : State σ β :=
  fun s => 
    let (s', x) := initialState s
    next x s'

instance : Monad (State σ) where
  pure := State.pure
  bind := State.bind

def get : State σ σ := fun s => (s, s)

def set (x : σ): State σ Unit := fun _ => (x, ())

inductive BinTree (α : Type) where
  | leaf : BinTree α
  | branch : BinTree α → α → BinTree α → BinTree α

-- Nicer draw function from claude
def BinTree.draw [ToString α] (indent : String := "") : BinTree α → String
  | .leaf => ""
  | .branch l x r =>
    r.draw (indent ++ "    ") ++ s!"{indent}{x}\n" ++ l.draw (indent ++ "    ")

instance [ToString α] : Repr (BinTree α) where
  reprPrec t _ := t.draw

def number (t : BinTree α) : BinTree (Nat × α) :=
  let rec helper : BinTree α → State Nat (BinTree (Nat × α))
    | BinTree.leaf => pure BinTree.leaf
    | BinTree.branch left x right => do
      let numberedLeft ← helper left
      let n ← get
      set (n + 1)
      let numberedRight ← helper right
      pure (BinTree.branch numberedLeft (n, x) numberedRight)

  (helper t 0).snd

def tree : BinTree Nat := BinTree.branch (BinTree.branch (BinTree.branch BinTree.leaf 342 BinTree.leaf) 32 (BinTree.branch BinTree.leaf 3424 BinTree.leaf)) 12 (BinTree.branch BinTree.leaf 43 BinTree.leaf)

#eval tree
#eval number tree

/- This is a better example for State σ α
The state is used for remembering the numbering of
the binary tree and the value is used for the 
resulting tree.
-/

/- Lookup example with nested actions -/
example [Monad m] (lookup : List α → Nat → m α) (xs : List α) : m (α × α × α × α) := do
  pure ((← lookup xs 0), (← lookup xs 2), (← lookup xs 4), (← lookup xs 6))
