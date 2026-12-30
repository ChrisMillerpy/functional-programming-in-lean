-- feline

-- Define a buffersize to represent the size of the block to read
-- we use 20 kilobytes, so 20 * 1024 bytes for the buffersize
def bufsize : USize := 20 * 1024

def helpString : String := "This is the help string."

-- we define the function dump, partial because we cannot prove it will
-- terminate. For the case of infinite input, it will not
-- this is an IO Action that takes a stream as input and returns no value on output
-- executing a sequence of commands with the do keyword in the definition line

-- Under the hood, a stream is a structure defined in Lean with a field for each POSIX stream operation.

-- copied from the definition
-- structure FS.Stream where
--   flush   : IO Unit
--   read    : USize → IO ByteArray
--   write   : ByteArray → IO Unit
--   getLine : IO String
--   putStr  : String → IO Unit
--   isTty   : BaseIO Bool
--   deriving Inhabited

-- the control flow here is basically a while loop
partial def dump (stream : IO.FS.Stream) : IO Unit := do
  let buf ← stream.read bufsize
  if buf.isEmpty then -- if we read nothing into the buffer (representing completion) do nothing
    pure () -- representing an action that takes an input of any type, does nothing, and returns the input.
  else -- if we did read something to the buffer, write this to stdout and then recursively call dump on the remaining stream
    let stdout ← IO.getStdout
    stdout.write buf
    dump stream

-- defines an IO action which takes in a file path and returns an optional stream
def fileStream (filename : System.FilePath) : IO (Option IO.FS.Stream) := do
  -- execute the filename.pathExists IO action and store the bool result in fileExists
  let fileExists ← filename.pathExists
  -- branch based on value of fileExists
  if not fileExists then -- if it doesn't exist
    let stderr ← IO.getStderr -- get the stderr stream
    stderr.putStrLn s!"File not found: {filename}" -- write file not found to stderr
    pure none -- run an action that returns nothing
  else -- if it does exist
    -- open the file at filename in the read mode
    -- store the handle in the handle name
    let handle ← IO.FS.Handle.mk filename IO.FS.Mode.read
    -- run an action that returns a stream containing the contents of the file
    pure (some (IO.FS.Stream.ofHandle handle)) 

-- defines an IO action which takes an exit code as a UInt32and a list of strings
-- and returns a UInt32. this is another recursive function.
-- this is not partial because Lists are by-definition finite
-- so termination can be proven.
def process (exitCode : UInt32) (args : List String) : IO UInt32 := do
  match args with -- look at what args is.
  | [] => pure exitCode -- if it is an empty list, run the pure action to return the exit code
  -- if it is not an empty list and the first string is "-", we are in the "read from stdin" mode
  | "-" :: args =>
    let stdin ← IO.getStdin -- get the standard input filestream
    dump stdin -- dump the contents of the stdin stream to stdout
    process exitCode args -- process the rest of the args
  -- if the list is non-empty and the first element is not "-" we assume it is a filename
  | filename :: args =>
    -- we need to make a stream from the contents of the file.
    -- the first step is to turn our string filename into a System.FilePath
    -- so that it can be passed to our fileStream action, we do this with the ⟨ ⟩
    -- syntax for calling the mk constructor of the System.FilePath structure
    -- then we pass this System.FilePath structure to the fileStream action which returns
    -- an optional Stream
    let stream ← fileStream ⟨filename⟩
    match stream with -- Since it is optional, must see if it is none or some
    | none => -- if none
      process 1 args -- process the remaining args, passing exit code 1
    | some stream => -- if some stream
      dump stream -- dump the contents of the stream to stdout
      process exitCode args -- process the rest of the args, passing exit code

def requestsHelp (args : List String) : Bool :=
  match args with
  | [] => false
  | "--help" :: _ => true
  | _ :: args => requestsHelp args

def displayHelp : IO UInt32 := do
  IO.println helpString
  pure 0

-- unlike the previous definitions, main is going to be a function not an action.
-- main can have one of three types

-- main : IO Unit -- programs that cannot read their CLI and always indicate success with
-- exit code 0

-- main : IO UInt32 -- programs that read no arguments but return exit codes
-- analogous to C's int main(void)

-- main : List String → IO UInt32 -- programs that read their arguments and return exit codes
-- analogous to C's int main(int argc, char **argv)

-- this function takes the list of args and returns a boolean
-- false if the args don't contain "--help"
-- true if they do
def main (args : List String) : IO UInt32 :=
  -- if (requestsHelp args) then
  if args.contains "--help" then
    displayHelp
  else
    match args with -- branch based on what args is
    | [] => process 0 ["-"] -- if no arguments, operate as if reading from stdin
    | _ => process 0 args -- if arguments, process them
