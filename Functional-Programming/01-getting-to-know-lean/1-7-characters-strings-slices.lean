-- Characters, Strings, and Slices

-- String use "", Char us ''

#eval "Hello" ++ ", world!" -- Append strings with ++

#eval "Hello".push '!' -- Push Char onto end with .push, String.push <String> <Char>

-- String Slices are a thing
-- many commands emit string slices

-- trim the whitespace left n right
#eval (String.trimAscii "  Hello, Spaces!   ").copy 

#eval String.drop "123456" 3 -- Drop first three chars in string
#eval String.dropEnd "87654321" 2 -- Drop last two chars in string

-- String.dropWhile and String.dropEndWhile are similar but use a
-- pattern instead of char count

-- String.Slice.copy returns String which is a copy of the content
-- of the String.Slice
#eval (("small tortoiseshell".drop 6).dropEnd 5).copy




-- Matching
-- dropWhile and dropEndWhile are overloaded, so can use several different
-- flavours of pattern

#eval "red admiral".dropEndWhile 'l' -- removes runs of the character
#eval "the the butterfly".dropWhile "the " -- removes runs of the string
#eval  ("a gray grayling".drop 2).dropWhile "gray " -- incomplete runs remain

-- Pattern may also be a function that returns true or false
-- Characters are removed until the func returns false
-- the function is applied to the Slice of removed characters
#eval ("red admiral".dropEndWhile Char.isAlpha).copy
