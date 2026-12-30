/- Exercises for Controlling instance search -/

structure PPoint (α : Type) where
  x : α
  y : α

/- Define an instance of HMul (PPoint α) α (PPoint α) 
that multiplies both projections by the scalar.
It should work for any type α for which there is a Mul α
instance.
-/

@[default_instance]
instance [Mul α] : HMul (PPoint α) α (PPoint α) where
  hMul p s := ⟨p.x * s, p.y * s⟩

def point : PPoint Float := ⟨2.5, 3.43⟩
#check HMul.hMul point
#eval point * 2.21297
