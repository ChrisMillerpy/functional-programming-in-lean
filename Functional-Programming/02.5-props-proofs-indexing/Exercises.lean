/- prove 2 + 3 = 5 and 15 - 8 = 7 -/
example : 2 + 3 = 5 := rfl
example : 15 - 8 = 7 := rfl

/- doesn't work for something that cannot be proven
simply by evaluation and recognition of equality -/
example : 5 < 18 := rfl

/- write a function that looks up the 5th entry in a list passing
evidence that it is safe to the function -/

def fifth (xs : List α) (ok : xs.length > 4):= xs[4]
