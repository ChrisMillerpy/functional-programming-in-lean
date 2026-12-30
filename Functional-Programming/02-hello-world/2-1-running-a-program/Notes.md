# Running a Program

The simplest way is to execute the command: `lean --run program.lean`
for example:

```
>>> lean --run Hello.lean
Hello, world!
```

When lean --run is used, it invokes the `main` definition in the program.
`main` should have type `IO Unit`. Thus main is not a function, as there
are no arrows (->) in its type. Instead it is a description of effects 
to be carried out.

`IO \alpha` is the type of a program that will either throw an error or
return a value of type `\alpha`. During execution, these may have side 
effects. These are referred to as `IO actions`. Unit is the lean equivalent
of C's `void`. It represents zero bits of information.

Lean distinguishes between evaluating expressions, which strictly adheres
to mathematical model of value-variable substitution and reduction of
sub-expressions without side effects, and execution of IO actions, which 
rely on an external system to interact with.

`IO.println` is an IO action that has type `String -> IO Unit`.
It takes a string, and writes to standard output, returning 
nothing in lean. If it did return something it would have
type `String -> IO \alpha` for \alpha a type other than Unit.


## Combining IO Actions

```
>>> lean --run CombiningIOActions.lean 
How would you like to be addressed?
Chris
Hello, Chris!
```

this program uses `def main : IO Unit := do`
the do keyword initiates a sequence of commands.

in a `do` block, `let` has a different meaning than in an 
ordinary expression. In expressions, the local definition let
can only be used in one expression, the one immediately following
the local definition.

In a `do` block, local bindings introduced by let are availible for 
the rest of the block.

When using let for a local definition, we used := syntax. But inside
a do block, \gets (equivalently \l, <-) are used when the value of 
the expression is an IO action that should be executed, with the result
of the action saved in the local variable.
