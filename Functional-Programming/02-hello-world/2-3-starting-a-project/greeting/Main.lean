import Greeting -- this imports the Greeting library for use in the Main.lean file
import Greeting.Smile -- this imports the Smile module from the Greeting Library

open Expression (happy) -- opens the expression namespace for use in the rest of the file, selects only the happy name to be usable.

-- #check happy
-- #check frown

-- the definition of the main action that the lean compiler will look for
def main : IO Unit :=
  -- this main action contains one IO action to be executed
  IO.println s!"Hello, {hello}, with {happy}!" -- this prints the interpolated string to stdout

