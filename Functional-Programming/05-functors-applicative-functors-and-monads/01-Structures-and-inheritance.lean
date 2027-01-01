/- Structures and Inheritance

Lets a structure take from another and expand
upon it
-/

structure MythicalCreature where
  large : Bool
deriving Repr

/- BTS, this defined an inductive type with one constructor, `mk` -/
#check MythicalCreature.mk -- >>> MythicalCreature.mk (large : Bool) : MythicalCreature

/- A function is created called MythicalCreature.large which
extracts the field from the constructor -/
#check MythicalCreature.large -- >>> MythicalCreature.large (self : MythicalCreature) : Bool


/- We can make a new structure that extends MythicalCreature
to add more fields.
-/

structure Monster extends MythicalCreature where
  vulnerability : String
deriving Repr

/- `extends MythicalCreature` states that every
Monster is a MythicalCreature. Implemented via composition
under the hood. The constructor of Monster takes a MythicalCreature
as well as the fields that it adds
-/

#check Monster.mk 
-- >>> Monster.mk (toMythicalCreature : MythicalCreature) (vulnerability : String) : Monster

/- A function in the Monster namespace is defined to get at the 
underlying MythicalCreature. This doesn't just let the Monster
be treated as MythicalCreature, it actually returns the MythicalCreature,
which has no knowledge of its monsterish features.
-/

#check Monster.toMythicalCreature
-- >>> Monster.toMythicalCreature (self : Monster) : MythicalCreature
#print Monster.toMythicalCreature
/- >>>
@[reducible] def Monster.toMythicalCreature : Monster → MythicalCreature :=
fun self ↦ self.1
<<<

This function just returns the first field in the structure,
since it was itself a MythicalCreature -/

def troll : Monster where
  large := true
  vulnerability := "sunlight"

#eval troll.toMythicalCreature -- >>> { large := true }

/- We can use the where and {} syntax just as we would
expect for instantiating a Monster, but using angle bracket
syntax exposes the nuance
-/

#eval ({large := true, vulnerability := "sunlight"} : Monster)
-- >>> { toMythicalCreature := { large := true }, vulnerability := "sunlight" }
#eval (⟨true, "sunlight"⟩ : Monster)
/- >>>
Application type mismatch: The argument
  true
has type
  Bool
but is expected to have type
  MythicalCreature
in the application
  Monster.mk true
<<< 

You need extra anglebrackets to get around this to construct the
MythicalCreature that Monster.mk expects in its first arg
-/

#eval (⟨⟨true⟩, "sunlight"⟩ : Monster)
-- >>> { toMythicalCreature := { large := true }, vulnerability := "sunlight" }

/- dot notation can work around inheritance, but not when
using the lookup function.

<<AHH this is why Monad.bind and Monad.pure don't work like I thought they would
and I had to use Monad.toApplicative.pure and Monad.toBind.bind>>
-/
#eval troll.large -- >>> true
#eval MythicalCreature.large troll
/- >>>
Application type mismatch: The argument
  troll
has type
  Monster
but is expected to have type
  MythicalCreature
in the application
  MythicalCreature.large troll
<<< -/

/- The same is true for user defined functions -/

def MythicalCreature.small (self : MythicalCreature) : Bool := !self.large
#eval troll.small -- >>> false
#eval MythicalCreature.small troll
/- >>>
Application type mismatch: The argument
  troll
has type
  Monster
but is expected to have type
  MythicalCreature
in the application
  MythicalCreature.small troll
<<< -/


/- ## Multiple Inheritance

We can go a bit deeper. Define a Helper also extending MythicalCreature
-/

structure Helper extends MythicalCreature where
  assistance : String
  payment : String
deriving Repr

def nisse : Helper where
  large := false
  assistance := "household tasks"
  payment := "porridge"

/- Now define a MonstrousAssistant that is both a Monster
and a Helper
-/

structure MonstrousAssistant extends Monster, Helper where
deriving Repr

def domesticatedTroll : MonstrousAssistant where
  large := true
  assistance := "heavy labour"
  payment := "toy goats"
  vulnerability := "sunlight"

/- This is now a diamond inheritance

  MythicalCreature

    /         \

Monster     Helper

    \         /

  MonstrousAssistant

In lean we handle this by taking the first specified
parent as the path to ancestors, and we copy the other
parents fields into the constructor
-/

#check MonstrousAssistant.mk
-- >>> MonstrousAssistant.mk (toMonster : Monster) (assistance payment : String) : MonstrousAssistant

/- How do we get a toHelper function now if the constructor
for MonstrousAssistant doesn't have a helper to return us? -/
#print MonstrousAssistant
/- >>>
structure MonstrousAssistant : Type
number of parameters: 0
parents:
  MonstrousAssistant.toMonster : Monster
  MonstrousAssistant.toHelper : Helper
fields:
  MythicalCreature.large : Bool
  Monster.vulnerability : String
  Helper.assistance : String
  Helper.payment : String
constructor:
  MonstrousAssistant.mk (toMonster : Monster) (assistance payment : String) : MonstrousAssistant
field notation resolution order:
  MonstrousAssistant, Monster, Helper, MythicalCreature
<<< -/

#print MonstrousAssistant.toHelper
/- >>>
@[reducible] def MonstrousAssistant.toHelper : MonstrousAssistant → Helper :=
fun self ↦ { toMythicalCreature := self.toMythicalCreature, assistance := self.assistance, payment := self.payment }
<<<

See that it constructs the Helper using the helper's constructor in 
curly brace notation, passing the MythicalCreature using the inherited
dot notation of self.toMythicalCreature, which is has via parent Monster,
and then it passes the remaining fields of the constructor manually.
-/

/- ## Default Declarations

Use default field definitions to instantiate a parent's structure 
based on the child's
-/

inductive Size where
  | small
  | medium
  | large
  deriving BEq, Repr

structure SizedCreature extends MythicalCreature where
  size : Size
  large := size == Size.large
deriving Repr

#eval ({size := Size.large} : SizedCreature)
-- >>> { toMythicalCreature := { large := true }, size := Size.large }
#eval ({size := Size.medium} : SizedCreature)
-- >>> { toMythicalCreature := { large := false }, size := Size.medium }

/- It is possible to make nonsense, by overriding the defaults
-/

#eval ({size := Size.large, large := false} : SizedCreature)
-- >>> { toMythicalCreature := { large := false }, size := Size.large }


/- Type Classes are structures under the hood.

Defining a type class defines a new structure and
adding an instance creates a value of that structure
type. This is added to internal tables for lookup
when needed.

Thus type classes can have inheritance and defaults
and all of that good stuff.
-/
