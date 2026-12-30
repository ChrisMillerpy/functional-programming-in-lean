/- Additional Conveniences

Shared argument types. This is simple, we have sseen it before
-/

def equal1? [BEq α] (x : α) (y : α) : Option α :=
  if x == y then
    some x
  else
    none

def equal2? [BEq α] (x y : α) : Option α :=
  if x == y then
    some x
  else
    none


/- Leading dot notation
In contexts where the inductive type is known one can 
use leading dot notation to call the constructors

Type.cons = .cons in unambiguous contexts

This is because these constructors and functions are in
the namespace of the type, and these namespaces can
be inferred from the context.
-/

inductive BinTree (α : Type) where
  | leaf : BinTree α
  | branch : BinTree α → α → BinTree α → BinTree α

def BinTree.mirror1 : BinTree α → BinTree α
  | BinTree.leaf => BinTree.leaf
  | BinTree.branch l x r => BinTree.branch (mirror1 r) x (mirror1 l)

def BinTree.mirror2 : BinTree α → BinTree α
  | .leaf => .leaf
  | .branch l x r => .branch (mirror2 r) x (mirror2 l)


def BinTree.empty : BinTree α := .leaf

#check (.empty : BinTree Nat) /- >>>
BinTree.empty : BinTree Nat
-/


/- Or-Patterns

you can trim down things like pattern matches quite a bit
-/

inductive Weekday where
  | monday
  | tuesday
  | wednesday
  | thursday
  | friday
  | saturday
  | sunday
deriving Repr

def Weekday.isWeekend1 (day : Weekday) : Bool :=
  match day with
  | Weekday.saturday => true
  | Weekday.sunday => true
  | _ => false

def Weekday.isWeekend2 : Weekday → Bool
  | .saturday | .sunday => true
  | _ => false
