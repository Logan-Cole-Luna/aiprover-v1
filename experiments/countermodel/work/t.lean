import Mathlib
set_option autoImplicit false
set_option pp.funBinderTypes true in
set_option pp.numericTypes true in
set_option pp.coercions.types true in
example : ∀ n : ℕ, (∑ x ∈ Finset.range n, (x : ℤ)) = 0 := by skip
example : ∀ n : ℕ, n < 20 := by plausible
example : ∀ (a b : List ℕ), a ++ b = b ++ a := by plausible
