-- Structures

-- Defining a structure introduces an entirely new irreducible type
#check 1.2 -- >>> 1.2 : Float
#check 2 -- >>> 2 : Nat
#check (2 : Float) -- >>> 2 : Float

-- Defining the structure for a cartesian point
structure Point where
  x : Float -- the first field in the type
  y : Float -- the second field in the type

-- Creating a variable of type Point
def origin : Point := { x := 0.0, y := 0.0 }
#eval origin

-- can access the fields of the structure with dot syntax
#eval origin.x
#eval origin.y

-- We can define functions of these new structures
def addPoints (p1 p2 : Point) : Point :=
  { x := p1.x + p2.x, y := p1.y + p2.y }

def distance (p1 p2 : Point) : Float :=
  Float.sqrt ((p1.x - p2.x) ^ 2.0 + (p1.y - p2.y) ^ 2.0)

-- You must state the structure when instantiating
#check {x := 0.0, y := 0.0 } -- >>> invalid {...} notation, expected type is not known
#check ({x := 0.0, y := 0.0 } : Point) -- >>> { x := 0.0, y := 0.0 } : Point


-- Updating Structures
-- under the hood you do not change values stored in a particular location of memory
-- instead you create a new instance and point the unchanged values at the old ones
-- and any changed values to the new one

-- This returns a new point where the x is zeroed and the y retains the old points y

def zeroX (p : Point) : Point :=
  { x := 0, y := p.y }

-- not ideal. If we add a z coordinate to the Point structure then we would
-- have to change this function definition to also include the { ..., z := p.z} 
-- value. A ballache for maintainability. Thus the `with` keyword comes into  play

def zeroY (p : Point) : Point :=
  { p with y := 0 }

-- Behind the scenes
-- Each structure has a `constructor` and this is much more limited than a python constr
-- No arbitrary init logic is allowed, just data gathering
-- function that runs to gather the data and return the structure
-- it is located in the Structure.mk field and can be called.
-- so the curly brace syntax is another way to invoke the constructor
-- TFAE

#check ({x := 0, y:= 0} : Point)
#check Point.mk 0 0

#check Point.mk -- >>> Point.mk (x y : Float) : Point
-- so it is a Float → Float → Point signature function

-- override constructor name as below
structure NewPoint where
  point :: -- this is the new name for the constructor function
  x : Float
  y : Float

#check NewPoint.point -- >>> NewPoint.point (x y : Float) : NewPoint
#check NewPoint.mk -- >>> Unknown constant `NewPoint.mk` \n\n Error code: lean.unknownIdentifier

-- similar to {} syntax calling the constructor
-- dot syntax for accessing fields calls the accesor function
-- TFAE
#eval origin.x -- instance.field
#eval Point.x origin -- Structure.accessor instance

-- Accessor dot notation works for more than just Structure fields,
-- See examples

-- TFAE
#eval String.append "one string" " and another"
#eval "one string".append " and another"

-- You can define functions in namespaces
def Point.modifyBoth (f : Float → Float) (p : Point) : Point :=
  { x := f p.x, y := f p.y }

def fourAndThree : Point := { x := 4.3, y:= 3.4 }

#eval Point.modifyBoth Float.floor fourAndThree -- >>> { x := 4.000000, y := 3.000000 }
#eval fourAndThree.modifyBoth Float.floor -- >>> { x := 4.000000, y := 3.000000 }


-- Exercises
structure RectangularPrism where
  height : Float
  width : Float
  depth : Float

def volume (prism : RectangularPrism) : Float := 
  prism.height * prism.width * prism.depth

structure Segment where
  a : Point
  b : Point

def length (segment : Segment) : Float :=
  ((segment.a.x - segment.b.x) ^ 2 + (segment.a.y - segment.b.y) ^ 2) ^ 0.5
