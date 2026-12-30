/- Additional Conveniences


### Constructor Syntax for Instances

Under the hood type classes are structure types and
instances are values of these types with
some extra fancy bits for searching etc.

So while we typically use 
`⟨...⟩` or `{a := ..., ...}` syntax for constructing structures 
  and
`where` syntax for constructing instances of type classes

technically we can use either or
-/

structure Tree : Type where
  latinName : String
  commonNames : List String

-- ⟨⟩ syntax to make structure
def oak : Tree :=
  ⟨"Quercus robur", ["common oak", "European oak"]⟩

-- {} syntax to make structure
def birch : Tree :=
  { latinName := "Betula pendula",
    commonNames := ["silver birch", "warty birch"]
  }

-- where syntax to make structure
def sloe : Tree where
  latinName := "Prunus spinosa"
  commonNames := ["sloe", "blackthorn"]

-- similarly

class Display (α : Type) where
  displayName : α → String

-- ⟨⟩ syntax to make instance
instance : Display Tree :=
  ⟨Tree.latinName⟩

-- {} syntax to make instance
instance : Display Tree :=
  {displayName := Tree.latinName}

-- where syntax to make instance
instance : Display Tree where
  displayName := Tree.latinName


/- Largely this freedom need not be exercised,
but on rare occasions it is convenient to be aware
of the flexibility.
-/

/- often defining things is more convenient for the 
writer and reader than populating shit tons of 
#eval and #check commands, thus we use the

`example args : res :=` syntax

this represents a definition where we don't provide a name

you see it a lot in the theorem side of lean too,
since we might want to demonstrate some proofing
without having to come up with a name for a theorem
and recall that theorem is just def for props, so 
example can be used instead
-/

example (n : Nat) (k : Nat) : Bool :=
  n + k == k + n
