-- types

-- The type system in Lean is crazy deep, dependant type theory is wild
-- I need to look into it more.
-- Specify the type of something with a colon and then the type.

-- Nat is the type for non-negative integers, no overflow concerns
#eval (1 + 2 : Nat) -- 3
#eval (1 - 2 : Nat) -- 0

-- Int is for all integers, positive and negative
#eval (1 + 2 : Int) -- = 3
#eval (1 - 2 : Int) -- = -1

-- #check checks the type of an expression without evaluating it
#check (1 + 2 : Int)
