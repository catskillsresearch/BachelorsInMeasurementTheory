module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Course21241

abbrev V := Fin 3 → ℝ

#check V

/-- The non-negative orthant cone C in V = ℝ³ -/
def C : Set V := {x | ∀ i : Fin 3, 0 ≤ x i}

#check C

end Course21241
