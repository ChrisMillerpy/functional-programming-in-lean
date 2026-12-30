/- Exercises for Type Classes and Polymorphism -/

inductive Even where
  | zero : Even
  | doubleSucc : Even → Even

-- Add
def Even.add : Even → Even → Even
  | .zero, k => k
  | .doubleSucc n, k => Even.doubleSucc (n.add k)

instance : Add Even where
  add := Even.add

-- Mul
def Even.mul : Even → Even → Even
  | .zero, _ => Even.zero
  | .doubleSucc n, k => n.mul k + k + k

instance : Mul Even where
  mul := Even.mul

-- ToString
def Even.toNat : Even → Nat
  | .zero => 0
  | .doubleSucc n => 2 + n.toNat

instance : ToString Even where
  toString x := toString (x.toNat)

/- Define an instance of OfNat for the Even datatype 
that uses recursive instance search.

So OfNat is supposed to allow our number literals to be
turned into type Even
-/

instance : OfNat Even 0 where
  ofNat := Even.zero

instance [OfNat Even n] : OfNat Even (n + 2) where
  ofNat := Even.doubleSucc (OfNat.ofNat n)

/- This works recursively/inductively. We try to convert the literal
to an even in the instance that it is ≥ 2 by looking for the instance
that allows us to construct the previous even number. This eventually
hits zero and then the answer bubbles out.
-/

#eval (0 : Even) -- 0 recursive instance searches
#eval (4 : Even) -- 2 recursive instance searches 4 → 2 → 0
#eval (254 : Even) -- 127 recursive instance searches 254 → 252 → ⋯ → 2 → 0
#eval (256 : Even) -- 127 + 1 recursive instance searches 256 → 254 → 252 → ⋯ → 2 TERMINATES

