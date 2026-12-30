/- Arrays and Indexing

The syntax for using list[] notation is also
defined with type classes and can be used for a variety
of types.
-/

/- ### Arrays 

much more efficient than linked lists. Unlike lists
which use a pointer at each .cons constructor, arrays
use contiguous memory. Much like c++ std::vector
So we get all the nice stuff like constant time lookup.

They behave much like lists.
-/

-- define arrays with #[] syntax
def northernTrees : Array String :=
  #["sloe", "birch", "elm", "oak"]

#eval northernTrees.size -- >>> 4
#eval northernTrees[2] -- >>> "elm"
#eval northernTrees[5]
/- >>>
failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
⊢ 5 < northernTrees.size
-/


/- ### Non-Empty Lists 

Can be defined as a structure.
-/

structure NonEmptyList (α : Type) : Type where
  head : α
  tail : List α

def idahoSpiders : NonEmptyList String := {
  head := "Banded Garden Spider",
  tail := [
    "Long-legged Sac Spider",
    "Wolf Spider",
    "Hobo Spider",
    "Cat-faced Spider"
  ]
}

-- What do we do if we want to use [] notation to access?

-- recursively define the get? function
def NonEmptyList.get? : NonEmptyList α → Nat → Option α
  | xs, 0 => some xs.head
  | {head := _, tail := []}, _ + 1 => none
  | {head := _, tail := h :: t}, n + 1 => get? {head := h, tail := t} n

#eval idahoSpiders.get? 0 -- >>> some "Banded Garden Spider"
#eval idahoSpiders.get? 10 -- >>> none

-- we could define this much nicer using list lookup [] syntax
def NonEmptyList.get? : NonEmptyList α → Nat → Option α
  | xs, 0 => some xs.head
  | xs, n + 1 => xs.tail[n]?

#eval idahoSpiders.get? 0 -- >>> some "Banded Garden Spider"
#eval idahoSpiders.get? 10 -- >>> none

/- definitions of what it means for an index to be in bounds
should be done with abbrev and not def since then the tactics
for solving can access this inequality
-/

abbrev NonEmptyList.inBounds (xs : NonEmptyList α) (i : Nat) :=
  i ≤ xs.tail.length

theorem atLeastThreeSpiders : idahoSpiders.inBounds 2 := by decide

theorem notSixSpiders : ¬idahoSpiders.inBounds 5 := by decide

/- the ¬ operator has low precedence so
¬idahoSpiders.inBounds 5 
is the same as
¬(idahoSpiders.inBounds 5)

We can write a lookup function (one that doesn't return
Option) using this abbrev
-/

def NonEmptyList.get (xs : NonEmptyList α) (i : Nat) (ok : xs.inBounds i) : α :=
  match i with
  | 0 => xs.head
  | n + 1 => xs.tail[n]

/- Overloading Indexing 

Indexing notation for a collection type
can be overloaded using with an instance
of the GetElem type class.

It has four parameters.
- the type of the collection
- the type of the index
- the type of the elements
- a function determining what counts as evidence
  that the index is in bounds

-/

class GetElem
    (coll : Type)
    (idx : Type)
    (item : outParam Type)
    (inBounds : outParam (coll → idx → Prop)) where
  getElem : (c : coll) → (i : idx) → inBounds c i → item

/- So for our nonemptylist we define an instance 
as follows.
-/

instance : GetElem (NonEmptyList α) Nat α NonEmptyList.inBounds where
  getElem := NonEmptyList.get 

/- With this instance, we can index into non-empty
lists just as easily as List
-/

#eval idahoSpiders[0] -- >>> "Banded Garden Spider"
#eval idahoSpiders[1] -- >>> "Long-legged Sac Spider"
#eval idahoSpiders[9]
/- >>>
failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
⊢ idahoSpiders.inBounds 9
-/

/- Because we can specify collection type
and index type, we can let new types index into
old things, for instance Pos could be a valid 
index for List
-/

-- instance : GetElem (List α) Pos α (fun list n => list.length > n.toNat) where
--   getElem (xs : List α) (i : Pos) ok := xs[i.toNat]

/- indexing can also be done with non-numeric indices 
for instance a Bool can be used to choose between fields
in a PPoint
-/

structure PPoint (α : Type) where
  x : α
  y : α

instance : GetElem (PPoint α) Bool α (fun _ _ => True) where
  getElem (p : PPoint α) (i : Bool) _ := if not i then p.x else p.y

/- We use the always true proof since there is never
a case where an index is invalid
-/

def point : PPoint Nat := ⟨1, 2⟩
#eval point[false] -- >>> 1
#eval point[true] -- >>> 2
