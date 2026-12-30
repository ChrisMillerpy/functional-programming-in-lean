-- getting to know lean

-- `#eval` is basically print() in python. It evaluates the expression and prints it.
-- lean is interactive, so you have to cursor over a value to show it in the infoview.

#eval 1 + 2

-- Lean allows to omit parentheses for function calls.
-- Here `String.append` is a function that takes two strings as arguments and appends them.
-- Note the absence of the comma separator between the arguments as well.

#eval String.append "Hello, " "Lean."

-- There are no conditional Statements in Lean, only conditional expressions
-- Lean has `if ... then ... else ...` chains
-- think ternary operator `boolean ? valTrue : valFalse` in C++
-- or the inline conditionals in python `valTrue if boolean else valFalse`

#eval if true then "valTrue" else "valFalse"
#eval if false then "valTrue" else "valFalse"

-- You use brackets more for order of operation stuff because we don't need them for function evaluatiosn

#eval String.append "Hello, " ( String.append "Sexy " "Lean")
