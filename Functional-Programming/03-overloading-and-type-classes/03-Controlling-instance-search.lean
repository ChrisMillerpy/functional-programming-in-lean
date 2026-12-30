/- Controlling Instance Search -/

inductive Pos : Type where
  | one : Pos
  | succ : Pos → Pos

def Pos.toNat : Pos → Nat
  | Pos.one => 1
  | Pos.succ n => n.toNat + 1

instance : ToString Pos where
  toString x := toString (x.toNat)

instance : OfNat Pos (n + 1) where -- we use the n + 1 here to allow this definition to work for any natural number that is a first order successor, i.e. for 1, 2, 3, ...
  ofNat := -- we are defining ofNat to be a function
    -- there is a recursive helper function here that maps Nat to Pos. 
    -- It takes a Nat and returns the (· + 1 : Pos), so (0 : Nat) → (1 : Pos), ...
    -- thus it is defined for every natural number input, mapping to every pos
    -- it is an enumeration of the positives via the naturals.
    let rec natPlusOne : Nat → Pos 
      | 0 => Pos.one
      | k + 1 => Pos.succ (natPlusOne k)

    -- call the helper of the n from the (n + 1) given
    natPlusOne n

/- ### HAdd 

HAdd takes three type parameters. two for the arguments
and one for the return type
-/

def addNatPos : Nat → Pos → Pos
  | 0, p => p
  | n + 1, p => Pos.succ (addNatPos n p)

def addPosNat : Pos → Nat → Pos
  | p, 0 => p
  | p, n + 1 => Pos.succ (addPosNat p n)

instance : HAdd Nat Pos Pos where
  hAdd := addNatPos

instance : HAdd Pos Nat Pos where
  hAdd := addPosNat

#eval (3 : Pos) + (5 : Nat) -- >>> 8
#eval (3 : Nat) + (5 : Pos) -- >>> 8


-- The definition of HAdd is very similar to the following

-- class HPlus (α : Type) (β : Type) (γ : Type) where
--   hPlus : α → β → γ
--
-- instance : HPlus Nat Pos Pos where
--   hPlus := addNatPos
--
-- instance : HPlus Pos Nat Pos where
--   hPlus := addPosNat

-- but HPlus is far less useful than HAdd
-- #eval toString (HPlus.hPlus (3 : Nat) (5 : Pos)) 
/- >>>
typeclass instance problem is stuck
  HPlus Nat Pos ?m.6

Note: Lean will not try to resolve this typeclass instance problem because the third type argument to `HPlus` is a metavariable. This argument must be fully determined before Lean will try to resolve the typeclass.

Hint: Adding type annotations and supplying implicit arguments to functions can give Lean more information for typeclass resolution. For example, if you have a variable `x` that you intend to be a `Nat`, but Lean reports it as having an unresolved type like `?m`, replacing `x` with `(x : Nat)` can get typeclass resolution un-stuck.
-/

-- we could get around this by assigning the type of the result
-- #eval (HPlus.hPlus (3 : Nat) (5 : Pos) : Pos) -- >>> 8
-- but this is kinda shitty

/- ### Output Parameters 

A better solution uses outParam to define γ
-/

class HPlus (α : Type) (β : Type) (γ : outParam Type) where
  hPlus : α → β → γ

instance : HPlus Nat Pos Pos where
  hPlus := addNatPos

instance : HPlus Pos Nat Pos where
  hPlus := addPosNat

#eval HPlus.hPlus (3 : Pos) (5 : Nat) -- >>> 8

/- ### Default Instances 

Default instances are instances that are available when not all
inputs are known. When one instance can be used, it will be used.

They increase compilation success, but sometimes introduce
unpredictability in instance search.

One usecase is making Add a special case of HAdd/HPlus
so that we can derive HAdd/HPlus from Add.
-/

instance [Add α] : HPlus α α α where
  hPlus := Add.add

-- The following falls back to Add
#eval HPlus.hPlus (3 : Nat) (5 : Nat) -- >>> 8
#check HPlus.hPlus (3 : Nat) (5 : Nat) -- >>> HPlus.hPlus 3 5 : Nat
#check HPlus.hPlus (3 : Nat) -- >>> HPlus.hPlus 3 : ?m.2 → ?m.3
-- yuck

/- But it can only work when both input types are known.
To fix this, we can use the `@[default_instance]` attribute
-/

@[default_instance]
instance [Add α] : HPlus α α α where
  hPlus := Add.add

#check HPlus.hPlus (3 : Nat) (5 : Nat) -- >>> HPlus.hPlus 3 5 : Nat
#check HPlus.hPlus (3 : Nat) -- >>> HPlus.hPlus 3 : Nat → Nat

-- much nicer

