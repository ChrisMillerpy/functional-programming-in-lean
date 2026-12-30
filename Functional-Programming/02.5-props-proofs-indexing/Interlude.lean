-- propositions, proofs, indexing

-- you can use square brackets to index into arrays and lists
def woodlandCritters : List String := ["hedgehog", "badger"]
#eval woodlandCritters[0]

-- indexing out of range gives compile time error instead of runtime error
-- like you would expect
#eval woodlandCritters[3]
/- >>>
failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
⊢ 3 < woodlandCritters.length
-/

/- Lean tried to prove that 3 < woodlandCritters.length and couldn't 
if this was the case then we know that the indexing was safe. -/

/- ### Propositions and Proofs

a proposition is a statement that is true or false
1 + 1 = 2, is a proposition that is true.
1 + 2 = 12, is a prop that is false.

a proof is a convincing argument that a proposition is true
a program's type describes the ways it can be interacted with.
Nat → List String is a function taking a nat and producing a 
list of strings.

In lean PROPOSITIONS ARE TYPES and proofs are the evidence that such a
type can exist.
-/


def onePlusOneIsTwo : 1 + 1 = 2 := rfl
/- The evidence for this proposition is the constructor rfl
short for reflexivity. See that rfl cannot be used to 
prove something that is not true like 1 + 2 = 13
since when 1 + 2 is evaluated we get 3, and 3 ≠ 13
so the expression is not true by reflexivity. -/

def onePlusTwoIsThirteen : 1 + 2 = 13 := rfl 
/-
▼ expected type (45:42-45:45)
⊢ 1 + 2 = 13

▼ 45:42-45:45: error:
Type mismatch
  rfl
has type
  ?m.16 = ?m.16
but is expected to have type
  1 + 2 = 13

▼ 45:5-45:25: error:
Not a definitional equality: the left-hand side
  1 + 2
is not definitionally equal to the right-hand side
  13
-/

/- when a proposition is proven it is a theorem. use the `theorem`
keyword instead of `def`
-/
-- we define a proposition
def OnePlusOneIsTwo : Prop := 1 + 1 = 2
-- we state the theorem name : its proposition := its proof
theorem onePlusOneIsTwo : OnePlusOneIsTwo := rfl

/- ### Tactics 
proofs are typically written with tactics rather than with
evidence directly. Tactics are small programs that 
construct evidence for a propostion. these run in proof state
that tracks the statement that is to be proven (called the goal)
along with the assumptions available to prove it.

to write proofs with tactics begin the definition with `by` keyword.
this puts lean into tactic mode, and you get ongoing feedback on the 
goals in the proof.-/

theorem onePlusThreeIsFour : 1 + 3 = 4 := by
  decide

/-the `decide` tactic invokes a decision procedure that mainly works
on concrete values.

there are other tactics
`simp` simplifies and `grind` is powerful but a little overwhelming-/


/- ### Connectives 

`and` `or` `true` `false` `not` are all called logical connectives
they define what counts as evidence of its truth.
For instance `A and B` (written A \and B => A ∧ B) requires a proof
of A and of B, thus the evidence to prove the full proposition will
be a pair that consists of evidence for A and for B.

Similarly A ∨ B would require either evidence for A or for B.

Most are defined like datatypes and they have constructors.
if A and B are props, then A ∧ B is a prop, evidence of A ∧ B
consists of the constructor And.intro
-/

#check And.intro -- ∀ {a b : Prop}, a → b → a ∧ b

def A : Prop := 1 + 1 = 2
def B : Prop := "Str".append "ing" = "String"

theorem addAndAppend : A ∧ B :=
  And.intro rfl rfl
-- notice we use no by since we are not entering tactic mode
-- we are just providing the evidence raw.

/- similarly, A ∨ B has two constructors, since it 
can either be made by A being proven or by B, so
we get two constructors Or.inl and Or.inr
-/

#check Or.inl -- ∀ {a b : Prop}, a → a ∨ b
#check Or.inr -- ∀ {a b : Prop}, b → a ∨ b

/- implication is represented with functions 
if A then B, is a function that takes evidence of A and 
produces evidence of B.

Because evidence for And is a constructor, it can be used 
with pattern matching -/

-- recall the syntax for a function can be `A : B` or : `A → B`
theorem andImpliesOr : A ∧ B → A ∨ B := 
  fun andEvidence =>
    match andEvidence with
    | And.intro a b => Or.inl a

#check andImpliesOr

/- connectives -/

#check True.intro -- true has evidence True.intro
#check False -- False has no evidence
#check And.intro -- A ∧ B has evidence And.intro
#check Or.inl -- A ∨ B has two evidence constructors
#check Or.inr
#check andImpliesOr -- A → B has evidence a function transforming evidence of A to evidence of B
-- not A `¬A` requires a function transforming A into evidence of False

/- decide tactic can prove theorems using these constructors `by decide`, it does this
by creating a Decidable (confusing tbh)-/

/- ### evidence as arguments
considering indexing into a list. To safely do it we would require
that the list meets a certain minimum size. For instance list[3]
requires that there are at least 4 elements in the list, since we
are accessing the fourth one.

for this lookup to be safe the easiest way to make it so is to have
a function that performs the indexing take evidence as an argument.
-/

def third {α : Type} (xs : List α) : α := xs[2]
/- >>>
failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
α : Type
xs : List α
⊢ 2 < xs.length
-/

/- we make a second argument to the function that we call ok, and it has the type
`xs.length > 1` i.e. it is evidence of the proposition that xs.length > 1 -/
def second {α : Type} (xs : List α) (ok : xs.length > 1) : α := xs[1]
/- >>>
α : Type
xs : List α
ok : xs.length > 1
⊢ Nat
-/

/- we can use the decide tactic since this can be proven using the simple logical connectives -/
#eval second woodlandCritters (by decide)
/- >>>
"badger"
-/

#check Decidable -- a class

-- in instances where providing the evidence to the function is not practical, make
-- the function return a Option instead so that if we fail, we can return none
