# greeting

## Structure

- `Main.lean` is the file where the lean compiler will look for the main action.
- `Greeting.lean` and `Greeting/Basic.lean` are the scaffolding of a support library for the program.
- `lakefile.toml` contains configuration that `lake` needs to build the application.
- `lean-toolchain` contains an identifier for the specific version of lean that is used for the project.

`lake` also initialises the project as a git repo with gitignore to ignore the basic lean stuff which you wouldn't want to commit.

## Building and Running

`lake build` builds the package. Placing executable `greeting` in `.lake/build/bin`
```
>>> lake build               
Build completed successfully (13 jobs).
```

```
>>> ls -alh .lake/build/bin
total 4672
drwxr-xr-x@ 6 chrismiller  staff   192B 12 Dec 14:11 .
drwxr-xr-x@ 5 chrismiller  staff   160B 12 Dec 14:11 ..
-rwxr-xr-x@ 1 chrismiller  staff   2.3M 12 Dec 14:11 greeting
-rw-r--r--@ 1 chrismiller  staff    16B 12 Dec 14:11 greeting.hash
-rw-r--r--@ 1 chrismiller  staff   932B 12 Dec 14:11 greeting.rsp
-rw-r--r--@ 1 chrismiller  staff   1.5K 12 Dec 14:11 greeting.trace
```

Executing this executable runs the project.

```
>>> ./.lake/build/bin/greeting 
Hello, world!
```

Alternatively, use `lake exe <project name>` to build and execute in one go.

```
>>> lake exe greeting
Hello, world!
```

## Lakefiles

By convention, packages and executable names are begin with lowercase letters, and Libraries begin with Upper Case letters.

Dependencies are declarations of other lean packages either local or from git repos.

Lake configuration files contain one package, but any number of libraries and executables.


## Libraries and Imports

Lean Libraries consist of hierarchically organized collection of source files, from which names can be imported, called modules. 

Adding a module means creating a file inside of the `<Library>/` directory.
Example: `Greeting/Smile.lean`
importing this module is done with `import Greeting.Smile`

Module name hierarchy is decoupled from namespace hierarchy. Modules are units of code distribution and namespaces are units of code organization. So names defined in `Greeting.Smile` are not automatically placed in the corresponding namespace `Greeting.Smile`. The happy expression we have defined is actually in the `Expression` namespace.

`open` is used to make contents of a namespace available, while `import` is used to make the contents of a source file available.

Namespaces can also be selectively opened, to pull in just a subset of the names in the namespace.
For instance look at the Main.lean file use of (happy) and definition of Greeting/Frown.lean
