/- Type Classes and Polymorphism 

Can be useful to make functions that work for any
overloading of a given function. E.g. IO.println 
works for anything that has a ToString instance.

This is indicated using a square bracket in the
type.
-/

#check IO.println -- >>> IO.println.{u_1} {α : Type u_1} [ToString α] (s : α) : IO Unit
-- takes an α for which ToString α is defined, and returns an IO Unit

/- ### Checking Polymorphic Functions' Types -/

#check (IO.println) -- >>> IO.println : ?m.1 → IO Unit
-- yields a type with metavariables since lean tried, and couldn't
-- discover enough information about the implicit types

-- suppress this attempt with @
#check @IO.println -- >>> @IO.println : {α : Type u_1} → [ToString α] → α → IO Unit


/- ### Defining Polymorphic Functions with Instance Implicits 

A function that sums the values in a list needs two instances.
An Add to add the elements and a 0 to represent sensible answer
for an empty list.
we can use [OfNat α 0] or [Zero α] to represent this empty
instance implicit. Zero is clearer
-/

def List.sumOfContents [Add α] [Zero α] : List α → α
  | [] => 0
  | x :: xs => x + xs.sumOfContents

def fourNats : List Nat := [1, 2, 3, 4]

#eval fourNats.sumOfContents -- >>> 10

/- Instances can take implicit arguments themselves
for instance, the only thing we need to define a sensible 
addition of PPoints, is that an Add instance exists for
the type α.
-/
structure PPoint (α : Type) where
  x : α
  y : α

-- this instance takes an instance implicit
instance [Add α] : Add (PPoint α) where
  add p1 p2 := ⟨p1.x + p2.x, p1.y + p2.y⟩

/- There is a load of stuff about why type classes are so
goated compared to overloaded functions, but it sounds very
complicated so I skip until I regret having done so...
-/

/- ### Methods and Implicit Arguments 

More complicated stuff...
-/

#check @OfNat.ofNat
-- >>> @OfNat.ofNat : {α : Type u_1} → (x : Nat) → [self : OfNat α x] → α
