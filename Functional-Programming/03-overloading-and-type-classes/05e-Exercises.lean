/- Exercises for Standard Classes

Write an instance of HAppend (List α) (NonEmptyList α) (NonEmptyList α)
and test it
-/

import «Functional-Programming».«03-overloading-and-type-classes».Modules.NonEmptyList

def hAppendListNEList : (List α) → (NonEmptyList α) → (NonEmptyList α)
  | [], ys => ys
  | x :: xs, {head := y, tail := ys} => {head := x, tail := xs ++ [y] ++ ys}

instance : HAppend (List α) (NonEmptyList α) (NonEmptyList α) where
  hAppend := hAppendListNEList

def elist : List Nat := []
def list : List Nat := [1, 2, 3]
def nelist : NonEmptyList Nat := ⟨4, [5, 6]⟩

#eval elist ++ nelist
/- >>>
{ head := 4, tail := [5, 6] }
-/

#eval list ++ nelist
/- >>>
{ head := 1, tail := [2, 3, 4, 5, 6] }
-/

-- it works !


/- Implement a functor instance for a binary tree datatype
-/

inductive BinTree (α : Type) where
  | leaf : BinTree α
  | branch : BinTree α → α → BinTree α → BinTree α

def leaf1 : BinTree Nat := .leaf
def leaf2 : BinTree Nat := .leaf
def tree : BinTree Nat := .branch leaf1 1 leaf2

#eval tree
/- >>> BinTree.branch (BinTree.leaf) 1 (BinTree.leaf)

tree ==

  1
 / \

-/

def mapTree (f : α → β) : (BinTree α) → (BinTree β)
  | .branch l x r => .branch (mapTree f l) (f x) (mapTree f r)
  | .leaf => .leaf
  

instance : Functor BinTree where
  map := mapTree

#eval (· + 2) <$> tree

/- >>> BinTree.branch (BinTree.leaf) 3 (BinTree.leaf)

tree ==

  3
 / \

-/
