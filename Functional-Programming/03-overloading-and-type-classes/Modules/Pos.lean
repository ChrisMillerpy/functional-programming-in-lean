/- Positive Numbers

In some applications it makes sense to not have zero.
-/

-- one might thing that we define the datatype to do this
inductive Pos : Type where
  | one : Pos
  | succ : Pos → Pos

def Pos.plus : Pos → Pos → Pos -- defining a function, we have the match on the two arguments remember the pattern matching definitions
  | Pos.one, k => Pos.succ k
  | Pos.succ n, k => Pos.succ (n.plus k)


instance : Add Pos where
  add := Pos.plus

def Pos.toNat : Pos → Nat
  | Pos.one => 1
  | Pos.succ n => n.toNat + 1

instance : ToString Pos where
  toString x := toString (x.toNat)

def Pos.mul : Pos → Pos → Pos
  | Pos.one, k => k
  | Pos.succ n, k => n.mul k + k

instance : Mul Pos where
  mul := Pos.mul


instance : OfNat Pos (n + 1) where 
  ofNat := 
    let rec natPlusOne : Nat → Pos 
      | 0 => Pos.one
      | k + 1 => Pos.succ (natPlusOne k)

    natPlusOne n
